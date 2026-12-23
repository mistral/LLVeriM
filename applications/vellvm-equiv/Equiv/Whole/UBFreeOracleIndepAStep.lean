import Equiv.Whole.UBFreeOracleIndepAAlloc
import Equiv.Whole.UBFreeOracleIndepBEnvStdio

/-!
# Oracle independence: the allocation steps composed

`UBFreeOracleIndepAAlloc`
proves the memory operations `Mem.alloca`, `Mem.malloc` and `Mem.free` under (B)'s renaming
`AddrRen`. This file composes them, with `RS.bind`, into the three steps that call them:

| step | lemma | premise |
|---|---|---|
| `allocaStep` (`Sem/Step.lean:962`) | `RS.allocaStep` | the count operand simulated (`hc`; `RS.opdEval` for a blind constant or a local) |
| `Libc.heapAlloc` (`Libc/Stdlib.lean:25`) | `RSL.heapAlloc` | `cfg.heapLimit = none`; `LibOk` on both oracles (inside `RSL`) |
| `Libc.freeChecked` (`Libc/Base.lean:578`) | `freeChecked_ren` | both memories `Placed`; the pointer is not `noprov`; offset 0 (`hoff`) |

* `RSL` is `RS` with `∀ n, o.int n ≠ 1` (`LibOk`, `Defs.lean:205`) assumed of both oracles: the
  allocation's success bit is then `true` on both sides (`run_allocSucceeds_libOk`), as `malloc_sim`
  needs (`not_mallocSim_ok`). `RSL.of_RS` lifts an `RS`, `RSL.bind` composes.
* `allocaStep` charges the stack (`Mem.charge`), which reads `used`/`peak`, no address
  (`AddrRen.charge`).
* `freeChecked` reads the block's address once, in `deallocArg`. `hoff : ∀ q, p = .val q → q.off = 0`
  is the lemma-local form of `RootOff0` (`UBFreeOracleIndepARootOff`): at offset 0 in
  placed memories `deallocArg` gives the same pointer on both sides (`deallocArg_ren`: the block's
  own pointer, or null at block 0, whose address `Placed.null` fixes). `freeGuard`'s reads
  (`fixedOf`, `liveOf`, the `nofree` and callback-cut state) are blind (`RS.fixedOf`, `RS.liveOf`,
  `*_blind`, `cxxMismatch_ren`, `cxxUnsettled_ren`), so `RS.freeGuard` and `RS.checkedTail` are `RS Eq`
  with no premise. A `noprov` pointer is excluded (`hnp`): its resolution reads the exposure state
  by address.

**Status: statements and proofs**, sorry-free.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAlloc

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Libc FVM.SemM
open Equiv.Whole.UBFreeOracleIndepB

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [Who]

def RSL {α β : Type} (Rv : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome α) (t : St),
    (∀ n, o.int n ≠ 1) → (∀ n, o'.int n ≠ 1) →
    StRen s s' → x.run o s = .ret l (r, t) →
      r = .error .oom ∨ (∃ l' t', y.run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', y.run o' s' = .ret l (r', t') ∧ ResRel Rv r r' ∧ StRen t t'

theorem RSL.of_RS {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RS Rv x y) :
    RSL Rv x y := fun o o' s s' l r t _ _ hs hx => h o o' s s' l r t hs hx

theorem RSL.bind {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M δ} (hx : RSL Rv x y) (hf : ∀ a b, Rv a b → RSL Rw (f a) (g b)) :
    RSL Rw (x >>= f) (y >>= g) := by
  intro o o' s s' l r t ho ho' hs h
  cases hxr : x.run o s with
  | div d => rw [run_bind_div hxr] at h; cases h
  | ret l1 p =>
    obtain ⟨r1, t1⟩ := p
    rcases hx o o' s s' l1 r1 t1 ho ho' hs hxr with hoom | ⟨l', t', hy⟩ | ⟨r', t', hy, hR, ht⟩
    · subst hoom; rw [run_bind_error hxr] at h; cases h; exact .inl rfl
    · exact .inr (.inl ⟨l', t', run_bind_error hy⟩)
    · cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          cases hR
          rw [run_bind_error hxr] at h; cases h
          exact .inr (.inr ⟨_, _, run_bind_error hy, rfl, ht⟩)
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          rcases hf a b hR o o' t1 t' l2 r t ho ho' ht h2 with hoom | ⟨l'', t'', hg⟩ | ⟨r'', t'', hg, hR', ht'⟩
          · exact .inl hoom
          · exact .inr (.inl ⟨_, _, by rw [run_bind_ok hy, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht'⟩)

theorem RSL.allocSucceeds :
    RSL (fun a b => a = true ∧ b = true) (Libc.allocSucceeds : M Bool) Libc.allocSucceeds := by
  intro o o' s s' l r t ho ho' hs hx
  rw [run_allocSucceeds_libOk ho] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_allocSucceeds_libOk ho' s', ⟨rfl, rfl⟩, hs.bump _⟩)


theorem RSL.allocOk {cfg : SemCfg} (hcfg : cfg.heapLimit = none) (size freed : Nat) :
    RSL (fun a b => a = true ∧ b = true) (Libc.allocOk cfg size freed : M Bool)
      (Libc.allocOk cfg size freed) := by
  unfold Libc.allocOk Libc.heapFits
  rw [hcfg]
  refine RSL.bind RSL.allocSucceeds fun a b ⟨ha, hb⟩ => ?_
  subst ha hb
  simp only [pure_bind]
  exact RSL.of_RS (RS.pure ⟨rfl, rfl⟩)

theorem RSL.heapAlloc {cfg : SemCfg} (hcfg : cfg.heapLimit = none) (fam : Fam) (size : Nat) :
    RSL Eq (Libc.heapAlloc cfg fam size : M Val) (Libc.heapAlloc cfg fam size) := by
  unfold Libc.heapAlloc
  refine RSL.bind (RSL.allocOk hcfg size 0) fun a b ⟨ha, hb⟩ => ?_
  subst ha hb
  refine RSL.bind (RSL.of_RS RS.chooseInt) fun c c' _ => ?_
  simp only [access_mem, memAccess_malloc]
  refine RSL.bind (RSL.of_RS RS.malloc) fun p p' hp => ?_
  subst hp
  exact RSL.of_RS (RS.pure rfl)

theorem RS.opdEval {ρ : Env} : (c : Opd) → (∀ k, c = .const k → cblind k = true) →
    RS Eq (c.eval ρ : M Val) (c.eval ρ)
  | .loc lvl, _ => by
    cases hv : ρ[lvl]? with
    | some v => rw [Opd.eval_loc hv]; exact RS.pure rfl
    | none => simp only [Opd.eval, hv]; exact RS.throw _
  | .const k, h => by rw [Opd.eval_const]; exact RS.eval k (h k rfl)

theorem RS.asInt (w : Nat) (v : Val) : RS Eq (v.asInt w : M (PVal w)) (v.asInt w) := by
  unfold Val.asInt
  split
  · split
    · exact RS.pure rfl
    · exact RS.throw _
  · exact RS.throw _

theorem RS.getDefined {w : Nat} (msg : String) (x : PVal w) :
    RS Eq (PVal.getDefined msg x : M (BitVec w)) (PVal.getDefined msg x) := by
  unfold PVal.getDefined
  split
  · exact RS.pure rfl
  · exact RS.throw _

theorem AddrRen.charge {m m' : Mem} (h : AddrRen m m') (B : Option Nat) (n : Nat) :
    (∃ e, m.charge B n = .error e ∧ m'.charge B n = .error e) ∨
      ∃ m1 m1', m.charge B n = .ok m1 ∧ m'.charge B n = .ok m1' ∧ AddrRen m1 m1' := by
  unfold Mem.charge
  rw [h.used, h.peak]
  split
  · refine .inr ⟨_, _, rfl, rfl, ?_⟩
    have := congrArg (fun z : Mem => { z with used := m'.used + n, peak := max m'.peak (m'.used + n) })
        (show Mem.blind m = Mem.blind m' from h)
    exact this
  · exact .inl ⟨_, rfl, rfl⟩

theorem RS.allocaStep (cfg : SemCfg) (ρ : Env) (static startsDead : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (align : Nat) (hc : RS Eq (count.eval ρ : M Val) (count.eval ρ)) :
    RS Eq (LLVM2Lean.IR.allocaStep cfg ρ static startsDead t cw count align : M Val)
      (LLVM2Lean.IR.allocaStep cfg ρ static startsDead t cw count align) := by
  unfold LLVM2Lean.IR.allocaStep
  refine RS.bind hc fun v v' hv => ?_
  subst hv
  refine RS.bind (RS.asInt cw v) fun x x' hx => ?_
  subst hx
  refine RS.bind (RS.getDefined _ x) fun n n' hn => ?_
  subst hn
  dsimp only
  have hj : ∀ u : Unit, RS Eq ((do
      let c ← chooseInt
      stackWrite (Stack.charge cfg.budget (cfg.cost.alloca static (n.toNat * t.allocSize)))
      let p ← LHeap.access ‹Who› (CReq.alloca (n.toNat * t.allocSize) (alignOr t align) startsDead c)
      pure (Val.ptr (PPtr.val p))) : M Val) (do
      let c ← chooseInt
      stackWrite (Stack.charge cfg.budget (cfg.cost.alloca static (n.toNat * t.allocSize)))
      let p ← LHeap.access ‹Who› (CReq.alloca (n.toNat * t.allocSize) (alignOr t align) startsDead c)
      pure (Val.ptr (PPtr.val p))) := by
    intro _
    refine RS.bind RS.chooseInt fun c c' _ => ?_
    rw [stackWrite_mem]
    refine RS.bind (RS.memWrite fun m m' h => ?_) fun _ _ _ => ?_
    · simpa [← Mem.charge_stack] using AddrRen.charge h _ _
    · simp only [access_mem, memAccess_alloca]
      exact RS.bind RS.alloca fun p p' hp => hp ▸ RS.pure rfl
  split
  · exact RS.bind (Rv := Eq) (RS.throw _) fun u _ _ => hj u
  · exact hj ()

theorem RS.get_bind {α : Type} {k : St → M α} (hk : ∀ s, k (St.blind s) = k s)
    (hk' : ∀ s, RS Eq (k s) (k s)) : RS Eq (get >>= k) (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t hs hx

theorem freeVias_blind (s : St) (via : Option Ptr) : (St.blind s).freeVias via = s.freeVias via := by
  cases via <;> simp [StG.freeVias, rootSets_blind]

theorem freeForbiddenVia_blind (s : St) (b : BlockId) (via : Option Ptr) :
    (St.blind s).freeForbiddenVia b via = s.freeForbiddenVia b via := by
  cases via <;> simp [StG.freeForbiddenVia, StG.freeForbidden, rootSets_blind] <;> rfl

theorem freeRuleForbids_blind (s : St) (b : BlockId) (via : Option Ptr) :
    (St.blind s).freeRuleForbids b via = s.freeRuleForbids b via := by
  simp [StG.freeRuleForbids, freeVias_blind]; rfl

theorem freeWhy_blind (s : St) (b : BlockId) (via : Option Ptr) :
    (St.blind s).freeWhy b via = s.freeWhy b via := by
  simp [freeVias_blind]; rfl

theorem fnNofreeOnly_blind (s : St) (b : BlockId) (via : Option Ptr) :
    (St.blind s).fnNofreeOnly b via = s.fnNofreeOnly b via := by
  simp [StG.fnNofreeOnly, freeForbiddenVia_blind, freeRuleForbids_blind]

theorem extFreeCut_blind (s : St) (b : BlockId) :
    (St.blind s).extFreeCut? b = s.extFreeCut? b := by
  simp [StG.extFreeCut?, StG.extLimits]; rfl

def FixRen (k k' : Option Fixed) : Prop :=
  (k = none ∧ k' = none) ∨ ∃ f a, k = some f ∧ k' = some { f with addr := a }

theorem RS.fixedOf (b : BlockId) :
    RS FixRen (LHeap.access ‹Who› (.fixedOf b) : M (Option Fixed)) (LHeap.access ‹Who› (.fixedOf b)) := by
  intro o o' s s' l r t hs hx
  simp only [access_mem, memAccess_fixedOf] at hx ⊢
  rw [run_memRead] at hx; cases hx
  refine .inr (.inr ⟨_, _, run_memRead _ _ _, ?_, hs⟩)
  show FixRen (s.mem.fixedOf b) (s'.mem.fixedOf b)
  rcases hs.mem.meta?_eq b with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
  · exact .inl ⟨by simp [Mem.fixedOf, h1], by simp [Mem.fixedOf, h2]⟩
  · exact .inr ⟨k.fixed, a, by simp [Mem.fixedOf, h1], by simp [Mem.fixedOf, h2]⟩

theorem RS.liveOf (b : BlockId) :
    RS (fun l l' : Mem.Liveness => l.live = l'.live)
      (LHeap.access ‹Who› (.liveOf b) : M Mem.Liveness) (LHeap.access ‹Who› (.liveOf b)) := by
  intro o o' s s' l r t hs hx
  simp only [access_mem, memAccess_liveOf] at hx ⊢
  rw [run_memRead] at hx; cases hx
  refine .inr (.inr ⟨_, _, run_memRead _ _ _, ?_, hs⟩)
  show (s.mem.livenessOf b).live = (s'.mem.livenessOf b).live
  rcases hs.mem.meta?_eq b with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
  · simp [Mem.livenessOf, h1, h2]
  · simp [Mem.livenessOf, h1, h2]

theorem cxxMismatch_ren (dc : Decl) (fam : Fam) (size : Option Nat) (k : Fixed) (a : BitVec 64)
    {l l' : Mem.Liveness} (hl : l.live = l'.live) :
    cxxMismatch dc fam size { k with addr := a } l' = cxxMismatch dc fam size k l := by
  unfold cxxMismatch; rw [hl]

theorem cxxUnsettled_ren (dc : Decl) (fam : Fam) (k : Fixed) (a : BitVec 64)
    {l l' : Mem.Liveness} (hl : l.live = l'.live) :
    cxxUnsettled dc fam { k with addr := a } l' = cxxUnsettled dc fam k l := by
  unfold cxxUnsettled; rw [hl]

theorem RS.checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    RS Eq (checkFree b via fam : M Unit) (checkFree b via fam) := by
  unfold LLVM2Lean.IR.checkFree
  simp only [St.freeAgeUnknown_eq, HeapReg.freeNote_mem]
  refine RS.get_bind (fun s => ?_) (fun s => ?_)
  · simp only [freeForbiddenVia_blind, freeRuleForbids_blind, freeWhy_blind]
    rfl
  · split
    · split
      · exact RS.pure rfl
      · exact RS.throw _
    · exact RS.pure rfl

def freeGuardTail (dc : Decl) (q : Ptr) (fam : Option Fam) (size : Option Nat) (fr nr : Bool) (s : St) : M (Option String) := do
      if let some fam := fam then
        if q.off = 0 then
          if let some k ← LHeap.access ‹Who› (.fixedOf q.blk) then
            let l ← LHeap.access ‹Who› (.liveOf q.blk)
            -- C++'s UB first; where C++ leaves the free open, `noreturn` decides first.
            if let some why := cxxMismatch dc fam size k l then ub why
            if let some why := cxxUnsettled dc fam k l then
              if nr then ub s!"@{dc.name} returned, but is noreturn"
              unsupported why
      return (if fr && fam.isSome && s.fnNofreeOnly q.blk (some q) then some fnNofreeWhy
        else none)

theorem RS.guardTail (dc : Decl) (q : Ptr) (fam : Option Fam) (size : Option Nat) (fr nr : Bool) (s : St) :
    RS Eq (freeGuardTail dc q fam size fr nr s) (freeGuardTail dc q fam size fr nr s) := by
  unfold freeGuardTail
  cases fam with
  | none => exact RS.pure rfl
  | some fam =>
    dsimp only
    split
    · refine RS.bind (RS.fixedOf q.blk) fun k k' hk => ?_
      rcases hk with ⟨rfl, rfl⟩ | ⟨f, a, rfl, rfl⟩
      · exact RS.pure rfl
      · dsimp only
        refine RS.bind (RS.liveOf q.blk) fun l l' hl => ?_
        rw [cxxMismatch_ren dc fam size f a hl, cxxUnsettled_ren dc fam f a hl]
        split
        · exact RS.throw _
        · split
          · split
            · exact RS.throw _
            · exact RS.throw _
          · exact RS.pure rfl
    · exact RS.pure rfl

theorem RS.freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (fr nr : Bool) :
    RS Eq (Libc.freeGuard dc pa p fam size fr nr : M (Option String))
      (Libc.freeGuard dc pa p fam size fr nr) := by
  unfold Libc.freeGuard
  cases p with
  | val q =>
    dsimp only
    split
    · have rest : RS Eq (do
          let s ← (get : M St)
          if fr = true then IR.checkFree q.blk (some q) fam
          freeGuardTail dc q fam size fr nr s) (do
          let s ← (get : M St)
          if fr = true then IR.checkFree q.blk (some q) fam
          freeGuardTail dc q fam size fr nr s) := by
        refine RS.get_bind (fun s => ?_) (fun s => ?_)
        · simp only [freeGuardTail, fnNofreeOnly_blind]
        · dsimp only
          split
          · exact RS.bind (Rv := Eq) (RS.checkFree _ _ _) fun _ _ _ => RS.guardTail dc q fam size fr nr s
          · exact RS.guardTail dc q fam size fr nr s
      split
      · exact RS.bind (Rv := Eq) (RS.throw _) fun _ _ _ => rest
      · exact rest
    · exact RS.pure rfl
  | _ => exact RS.pure rfl

/-- `freeChecked` after its pointer is resolved and passed through `deallocArg`. -/
def freeCheckedTail (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) : M Unit := do
  let why ← freeGuard dc (paramAt dc.paramAttrs 0) p (some fam) none true nr
  LHeap.access ‹Who› (.free fam p)
  let _ ← (match p with
    | .val q => if q ≠ Ptr.null then (do
        if let some c := (← get).extFreeCut? q.blk then throw (.cut c)) else pure ()
    | _ => pure () : M Unit)
  let _ ← (match why with | some w => ub w | none => pure () : M Unit)

theorem RS.checkedTail (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    RS Eq (freeCheckedTail dc fam p nr) (freeCheckedTail dc fam p nr) := by
  unfold freeCheckedTail
  refine RS.bind (RS.freeGuard _ _ _ _ _ _ _) fun why _ h => ?_
  subst h
  simp only [access_mem, memAccess_free]
  refine RS.bind (RS.free fam p) fun _ _ _ => ?_
  refine RS.bind (Rv := Eq) ?_ fun _ _ _ => ?_
  · cases p with
    | val q =>
      dsimp only
      split
      · refine RS.get_bind (fun s => ?_) (fun s => ?_)
        · simp only [extFreeCut_blind]
        · split
          · exact RS.throw _
          · exact RS.pure rfl
      · exact RS.pure rfl
    | _ => exact RS.pure rfl
  · cases why with
    | some w => exact RS.throw _
    | none => exact RS.pure rfl


theorem freeChecked_eq_val (dc : Decl) (fam : Fam) (q : Ptr) (nr : Bool) :
    (freeChecked dc fam (.val q) nr : M Unit) =
      (memRead (fun mm => .ok (mm.fixedOf q.blk)) >>= fun k =>
        freeCheckedTail dc fam (deallocArg k (.val q)) nr) := by
  unfold Libc.freeChecked freeCheckedTail PPtr.resolveP PPtr.resolveR PPtr.fixedR
  simp only [access_mem, memAccess_fixedOf, pure_bind]
  rfl

theorem freeChecked_eq_poison (dc : Decl) (fam : Fam) (nr : Bool) :
    (freeChecked dc fam .poison nr : M Unit) = freeCheckedTail dc fam .poison nr := by
  unfold Libc.freeChecked freeCheckedTail PPtr.resolveP PPtr.resolveR PPtr.fixedR
  simp only [pure_bind, deallocArg_poison]
  rfl

/-- In placed memories renamed to each other, `deallocArg` sends a pointer at offset 0 to the
same pointer on both sides: the block's own pointer if the block is not 0, null at block 0
(`Placed.null`: its address is 0 at every placement). -/
theorem deallocArg_ren {m m' : Mem} (h : AddrRen m m') (hP : m.Placed) (hP' : m'.Placed)
    {q : Ptr} (hoff : q.off = 0) :
    deallocArg (m.fixedOf q.blk) (.val q) = deallocArg (m'.fixedOf q.blk) (.val q) := by
  rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
  · simp [Mem.fixedOf, h1, h2]
  · by_cases hb : q.blk = 0
    · have e1 := (hP.null k (hb ▸ h1)).1
      have e2 := (hP'.null _ (hb ▸ h2)).1
      simp only at e2
      subst e2
      simp [Mem.fixedOf, h1, h2, deallocArg, PPtr.addrF, hoff, e1]
    · cases e1 : m.fixedOf q.blk with
      | none => simp [Mem.fixedOf, h1] at e1
      | some f =>
        cases e2 : m'.fixedOf q.blk with
        | none => simp [Mem.fixedOf, h2] at e2
        | some f' => rw [deallocArg_placed hP hb hoff e1, deallocArg_placed hP' hb hoff e2]

/-- **`freeChecked` under renaming**, from placed start states, at a pointer with provenance at
offset 0 (`hoff`, the `RootOff0` shape) or poison (`hnp`: not a pointer without
provenance, whose resolution reads the exposure state). -/
theorem freeChecked_ren (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool)
    (hnp : ∀ a r sl ts, p ≠ .noprov a r sl ts) (hoff : ∀ q, p = .val q → q.off = 0)
    (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome Unit) (t : St)
    (hs : StRen s s') (hP : s.mem.Placed) (hP' : s'.mem.Placed)
    (hx : (freeChecked dc fam p nr : M Unit).run o s = .ret l (r, t)) :
    r = .error .oom ∨ (∃ l' t', (freeChecked dc fam p nr : M Unit).run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', (freeChecked dc fam p nr : M Unit).run o' s' = .ret l (r', t') ∧ ResRel Eq r r' ∧ StRen t t' := by
  cases p with
  | noprov a r sl ts => exact absurd rfl (hnp a r sl ts)
  | poison =>
    rw [freeChecked_eq_poison] at hx ⊢
    exact RS.checkedTail dc fam .poison nr o o' s s' l r t hs hx
  | val q =>
    have hq := hoff q rfl
    rw [freeChecked_eq_val] at hx ⊢
    rw [run_bind_ok (run_memRead_at (fun mm => Except.ok (mm.fixedOf q.blk)) o s), T.prepend_nil] at hx
    rw [run_bind_ok (run_memRead_at (fun mm => Except.ok (mm.fixedOf q.blk)) o' s'), T.prepend_nil]
    rw [← deallocArg_ren hs.mem hP hP' hq]
    exact RS.checkedTail dc fam _ nr o o' s s' l r t hs hx

/-! ## Rule 6 (proved): where `freeChecked_ren`'s premises are needed

`LibOk` and `hoff` have their pair in `UBFreeOracleIndepAAlloc` (`not_mallocSim_ok`,
`dealloc_offset_needed`). `Placed` is needed for `deallocArg_ren`: below, a block whose base is 0 on
one side only (not placed there) frees nothing on that side and the block on the other. -/

namespace UBFreeOracleIndepAStepExamples
open UBFreeOracleIndepAAllocExamples

theorem dealloc_placed_needed :
    deallocArg (some (kH 0)) (.val ⟨1, 0, []⟩) = .val Ptr.null ∧
      deallocArg (some (kH 16)) (.val ⟨1, 0, []⟩) = .val ⟨1, 0, []⟩ := by
  constructor <;> decide

/-- The instance: with a non-zero base on both sides (as `Placed` gives a non-null block), both
keep the pointer. -/
example : deallocArg (some (kH 8)) (.val ⟨1, 0, []⟩) = .val ⟨1, 0, []⟩ ∧
    deallocArg (some (kH 16)) (.val ⟨1, 0, []⟩) = .val ⟨1, 0, []⟩ :=
  ⟨deallocArg_root rfl (by decide), deallocArg_root rfl (by decide)⟩

end UBFreeOracleIndepAStepExamples

end Equiv.Whole.UBFreeOracleIndepAAlloc
