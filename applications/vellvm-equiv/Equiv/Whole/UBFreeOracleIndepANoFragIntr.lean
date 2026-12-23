import Equiv.Whole.UBFreeOracleIndepANoFragFn
import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBInit

/-!
# A memory intrinsic keeps `NoFragAt`

Proves `NoFragIntrCase` (`UBFreeOracleIndepANoFragFn.lean`):
`beginCall` at an F4 call of `llvm.memcpy`/`memmove`/`memset` leaves no pointer fragment outside
the argv blocks `A`, when there was none before.

`copyRun_beginCall_intr` (`.mem`) gives only `MemCopyOk`, whose fragment clause allows a fragment
copied out of `A`. Here the copy's source is shown to avoid `A`:

* the call's arguments are evaluated in registers that avoid `A` but for `@main`'s `argv` level
  (`EnvAvoidL`), and an F4 call does not read that level (`funcL4`'s `argvUnused`,
  `UBFreeOracleIndepB.instUsesLoc_argv`); constants point to null or to globals, which avoid `A`
  (`AddrsA`). So every argument avoids `A` (`keeps_evalCallArgs_avoid`);
* `asPtr` and `resolveP` keep such a pointer (`PAvoid`: a `.val` outside `A` or `poison`), so the
  source of `Mem.memcpy`/`memmove` is outside `A` and its bytes are no fragment
  (`notFrag_bytesOf`); `memset` and the poison masks write no fragment.

`NFRun A a mm P x` is `.mem`'s `CopyRun` with `MemCopyOk` replaced by "`NoFragAt A` is kept".

| step | lemma |
|---|---|
| `Mem.memcpy`/`memmove` from a source avoiding `A` | `noFragAt_memcpy`, `noFragAt_memmove` |
| `Mem.memset`, `maskUnread`/`maskCopied` | `noFragAt_memset`, `noFragAt_maskCopied` |
| `Intrinsic.exec` (memcpy/memmove/memset, `bulk = none`) | `nfRun_intrExec` |
| arguments (`evalCallArgs`) avoid `A` | `keeps_evalCallArgs_avoid` |
| `beginCall`'s intrinsic arm | `nfRun_beginCall_intr` |
| the named hypothesis | `noFragIntrCase : NoFragIntrCase` |
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFragIntr

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole FVM.SemM
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Whole.UBFreeOracleIndepAMem Equiv.Whole.UBFreeOracleIndepAFnStep
open Equiv.Whole.UBFreeOracleIndepANoFrag Equiv.Whole.UBFreeOracleIndepANoFragFn
open Equiv.Whole.UBFreeOracleIndepB (NotFrag EnvAvoidL PAvoid VAvoid AddrsA ArgvL notFrag_poisons
  applyLeaf_empty_int' applyLeaf_empty_ptr)

set_option autoImplicit false

/-! ## Memory facts -/

section Mem
variable {A : List BlockId}

/-- A write of non-fragment bytes keeps `NoFragAt`. -/
theorem noFragAt_writeBytes {mm : Mem} (h : NoFragAt A mm) (b0 : BlockId) (o0 : Nat) (bs : List Byte)
    (hbs : ∀ x ∈ bs, NotFrag x) : NoFragAt A (mm.writeBytes b0 o0 bs) := by
  intro b hb k
  rw [Mem.byteAt_writeBytes]
  split
  · exact hbs _ (List.getElem_mem _)
  · exact h b hb k

/-- The bytes a copy reads from a source outside `A` (`Mem.bytesOf`: poison from a dead block, else
the source's bytes) are no fragment. -/
theorem notFrag_bytesOf {mm : Mem} (h : NoFragAt A mm) (k : BlockMeta) (p : Ptr) (hp : p.blk ∉ A)
    (n : Nat) : ∀ x ∈ mm.bytesOf k p n, NotFrag x := by
  intro x hx
  unfold Mem.bytesOf at hx
  split at hx
  · exact notFrag_poisons n x hx
  · simp only [Mem.readBytes, List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact h _ hp _

theorem noFragAt_memcpy {mm mm' : Mem} {dst src : PPtr} {len : Nat} (hs : PAvoid A src)
    (h : mm.memcpy dst src len = .ok mm') (hN : NoFragAt A mm) : NoFragAt A mm' := by
  by_cases hl : len = 0
  · unfold Mem.memcpy at h; simp only [hl, ↓reduceIte] at h; cases h; exact hN
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hl
    obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hl
    exact noFragAt_writeBytes hN _ _ _ (notFrag_bytesOf hN ks s (hs.1 s rfl) len)

theorem noFragAt_memmove {mm mm' : Mem} {dst src : PPtr} {len : Nat} (hs : PAvoid A src)
    (h : mm.memmove dst src len = .ok mm') (hN : NoFragAt A mm) : NoFragAt A mm' := by
  by_cases hl : len = 0
  · unfold Mem.memmove at h; simp only [hl, ↓reduceIte] at h; cases h; exact hN
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h hl
    obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hl
    exact noFragAt_writeBytes hN _ _ _ (notFrag_bytesOf hN ks s (hs.1 s rfl) len)

theorem noFragAt_memset {mm mm' : Mem} {dst : PPtr} {v : PVal 8} {len : Nat}
    (h : mm.memset dst v len = .ok mm') (hN : NoFragAt A mm) : NoFragAt A mm' := by
  unfold Mem.memset at h
  by_cases h0 : len = 0
  · simp only [h0, ite_true] at h; cases h; exact hN
  · simp only [h0, ite_false, bind, Except.bind, pure, Except.pure] at h
    cases hd : Mem.deref dst len 1 with
    | error e => rw [hd] at h; cases h
    | ok d =>
      rw [hd] at h
      simp only at h
      cases hk : mm.check d len 1 .write with
      | error e => rw [hk] at h; cases h
      | ok k =>
        rw [hk] at h
        cases h
        refine noFragAt_writeBytes hN _ _ _ fun x hx => ?_
        rw [List.eq_of_mem_replicate hx]
        cases v <;> trivial

/-- A mask (`Mem.maskUnread`) writes poison only. -/
theorem noFragAt_maskUnread {mm : Mem} (h : NoFragAt A mm) (p : PPtr) (ur : List Nat) :
    NoFragAt A (mm.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact h
  · split
    · rename_i q
      have : ∀ (l : List Nat) (m0 : Mem), NoFragAt A m0 →
          NoFragAt A (l.foldl (fun m y => m.writeBytes q.blk y [Byte.poison]) m0) := by
        intro l
        induction l with
        | nil => exact fun _ h => h
        | cons y ys ih =>
          intro m0 h
          exact ih _ (noFragAt_writeBytes h _ _ _ fun x hx => by
            rw [List.mem_singleton.1 hx]; trivial)
      exact this _ _ h
    · exact h

theorem noFragAt_maskCopied {mm : Mem} (h : NoFragAt A mm) (d s : PPtr) (ur : List Nat) :
    NoFragAt A (mm.maskCopied d s ur) := by
  unfold Mem.maskCopied
  split
  · exact noFragAt_maskUnread h _ _
  · exact h

end Mem

/-! ## Runs that keep `NoFragAt A` -/

/-- **A run that keeps `NoFragAt A`**: `.mem`'s `CopyRun` with "`NoFragAt A` before gives
`NoFragAt A` after" in place of `MemCopyOk`; the address table is kept. -/
def NFRun (A : List BlockId) (a : Addrs) (mm : Mem) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ o s l r s₁, s.addrs = a → s.mem = mm → x.run o s = .ret l (r, s₁) →
    s₁.addrs = a ∧ (NoFragAt A mm → NoFragAt A s₁.mem) ∧ ∀ v, r = .ok v → P v

namespace NFRun
variable {A : List BlockId} {a : Addrs} {mm : Mem} {α β : Type}

theorem ofKeeps {P : α → Prop} {x : M α} (h : Keeps a mm P x) : NFRun A a mm P x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
    ⟨h1, fun hN => by rw [h2]; exact hN, h3⟩

theorem bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : NFRun A a mm Q x)
    (hf : ∀ v mm₁, (NoFragAt A mm → NoFragAt A mm₁) → Q v → NFRun A a mm₁ P (f v)) :
    NFRun A a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      obtain ⟨h1, h2, h3⟩ := hf v s₁.mem hm₁ (hP v rfl) o s₁ l₂ r s₂ ha₁ rfl h₂
      exact ⟨h1, fun hN => h2 (hm₁ hN), h3⟩

theorem keeps_bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : Keeps a mm Q x)
    (hf : ∀ v, Q v → NFRun A a mm P (f v)) : NFRun A a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, fun hN => by rw [hm₁]; exact hN, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf v (hP v rfl) o s₁ l₂ r s₂ ha₁ hm₁ h₂

theorem mono {P Q : α → Prop} {x : M α} (h : NFRun A a mm P x) (hPQ : ∀ v, P v → Q v) :
    NFRun A a mm Q x := fun o s l r s₁ ha hm hx =>
  let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
  ⟨h1, h2, fun v hv => hPQ v (h3 v hv)⟩

theorem memWrite' (f : Mem → Except Outcome Mem)
    (h : ∀ mm', f mm = .ok mm' → NoFragAt A mm → NoFragAt A mm') :
    NFRun A a mm (fun _ => True) (memWrite f : M Unit) := by
  intro o s l r s₁ ha hm hx
  rw [run_memWrite] at hx
  cases hf : f s.mem with
  | error e =>
    rw [hf] at hx; cases hx
    exact ⟨ha, fun hN => by rw [hm]; exact hN, fun _ h' => by cases h'⟩
  | ok mm' =>
    rw [hf] at hx; cases hx
    subst hm
    exact ⟨ha, h mm' hf, fun _ _ => trivial⟩

theorem pure' {P : α → Prop} {v : α} (h : P v) : NFRun A a mm P (pure v : M α) :=
  ofKeeps (Keeps.pure' h)

theorem throw' {P : α → Prop} (e : Outcome) : NFRun A a mm P (throw e : M α) :=
  ofKeeps (Keeps.throw' e)

theorem throw_bind {P : β → Prop} (e : Outcome) {f : α → M β} :
    NFRun A a mm P ((throw e : M α) >>= f) :=
  keeps_bind' (Q := fun _ => False) (Keeps.throw' e) fun _ h => h.elim

theorem fix_bind {P : β → Prop} {x : M α} {f : α → M β}
    (ha : Fixes StG.addrs x) (hm : Fixes StG.mem x) (hf : ∀ v, NFRun A a mm P (f v)) :
    NFRun A a mm P (x >>= f) :=
  keeps_bind' (Keeps.ofFixes ha hm) fun v _ => hf v

end NFRun

/-! ## Pointers and values that avoid `A` -/

section
variable [Who] {A : List BlockId} {a : Addrs} {mm : Mem}

attribute [local semwalk] mkeeps_ub mkeeps_checkEffect mkeeps_checkRead mkeeps_checkWrite
  mkeeps_resolveR mkeeps_poisonInits mkeeps_throwIllFormed mkeeps_unsupported mkeeps_asInt
  mkeeps_getDefined mkeeps_liftExcept mkeeps_getMem mkeeps_memRead mkeeps_fixedOf mkeeps_liveOf
  mkeeps_checkR mkeeps_checkAtomicWrite mkeeps_copyOverlapUB mkeeps_volatileBulk mkeeps_volatileAfter
  mkeeps_checkInlineRanges mkeeps_memLen mkeeps_immBool mkeeps_resolvePd mkeeps_fixedR
  mkeeps_applyLeaf mkeeps_applyPoison mkeeps_resolveP mkeeps_byvalForbidden mkeeps_storeBackRead
  mkeeps_checkDerefBytes mkeeps_checkDeref mkeeps_byvalBytes mkeeps_abiCheck mkeeps_checkAttrsAll
  mkeeps_checkAbi mkeeps_checkArg mkeeps_checkStoreBacks mkeeps_raiseRefused
  mkeeps_asPtr

omit [Who] in
/-- A value of `.ops`'s `VK false (· ∉ A)` avoids `A`. -/
theorem vAvoid_of_vk {v : Val} (h : VK false (· ∉ A) v) : VAvoid A v := by
  induction h with
  | int w x => exact .int w x
  | ptr p hp =>
    refine .ptr p ⟨fun q hq => ?_, fun x r s st hq => ?_⟩
    · subst hq; exact hp
    · subst hq; exact absurd (show false = true from hp) (by decide)
  | byte bs _ => exact .byte bs
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

omit [Who] in
theorem keeps_asPtr_avoid {v : Val} (hv : VAvoid A v) : Keeps a mm (PAvoid A) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact Keeps.pure' hp
  | _ => exact Keeps.throw' _

omit [Who] in
theorem keeps_resolveP_avoid {p : PPtr} (hp : PAvoid A p) (n : Nat) :
    Keeps a mm (PAvoid A) (p.resolveP n : M PPtr) := by
  cases p with
  | noprov x r s st => exact absurd rfl (hp.2 x r s st)
  | val q =>
    unfold PPtr.resolveP PPtr.resolveR
    simp only [pure_bind]
    exact Keeps.pure' hp
  | poison =>
    unfold PPtr.resolveP PPtr.resolveR
    simp only [pure_bind]
    exact Keeps.pure' hp

/-- **An F4 operand that does not read `@main`'s `argv` avoids `A`**: a register other than `argv`
(`EnvAvoidL`), or a constant (null or a global, `AddrsA`). -/
theorem keeps_opdEval_avoid {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a) :
    ∀ o : Opd, Equiv.Corr.opdL4 o = true → (∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k o = false) →
      Keeps a mm (VAvoid A) (o.eval ρ : M Val)
  | .loc lvl, _, hu => by
    cases hv : ρ[lvl]? with
    | some v =>
      rw [Opd.eval_loc hv]
      exact Keeps.pure' (hρ.get hv fun hk => by
        have := hu lvl hk
        simp [Equiv.Corr.opdIsLoc] at this)
    | none =>
      simp only [Opd.eval, hv]
      exact Keeps.throwIllFormed' _
  | .const c, h, _ => by
    rw [Opd.eval_const]
    exact (keeps_constEval (P := (· ∉ A)) hA.null
      (fun _ p hg => hA.globals p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))) c h).mono
      fun _ hv => vAvoid_of_vk hv

theorem keeps_applyLeaf_avoid {v : Val} (hv : VAvoid A v) :
    Keeps a mm (VAvoid A) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact Keeps.pure' hv
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    refine Keeps.memRead' _ fun w hw => ?_
    cases hw
    split
    · exact hv
    · exact .ptr _ (PAvoid.poison A)
  | _ => exact Keeps.pure' hv

theorem keeps_applyPoison_avoid {v : Val} (hv : VAvoid A v) :
    Keeps a mm (VAvoid A) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    cases hv with
    | vec _ hvs =>
      refine Keeps.bind' (Keeps.mapM' (Pa := VAvoid A) (fun _ hx => keeps_applyLeaf_avoid hx) vs hvs)
        fun ws hws => ?_
      exact Keeps.pure' (.vec _ hws)
  | _ => simp only [ValMd.applyPoison]; exact keeps_applyLeaf_avoid hv

/-- `checkArg` without attributes keeps avoidance. -/
theorem keeps_checkArg_avoid (what : String) {v : Val} (hv : VAvoid A v) :
    Keeps a mm (fun x => ∃ w, x = ArgPre.val w ∧ VAvoid A w) (checkArg what [{}, {}] v : M ArgPre) := by
  have e : (checkAttrsAll what [{}, {}] {} v true : M Val) = (do
      let v1 ← ValMd.applyPoison {} v
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
    unfold checkAttrsAll
    simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
      show ({} : ParamAttrs).derefBytes = 0 from rfl]
  unfold checkArg
  rw [e]
  refine Keeps.bind' (Keeps.bind' (keeps_applyPoison_avoid hv) fun v1 h1 =>
    Keeps.bind' (keeps_applyPoison_avoid h1) fun v2 h2 => keeps_applyPoison_avoid h2) fun w hw => ?_
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  exact Keeps.pure' ⟨w, rfl, hw⟩

/-- An F4 call argument (`opdL4`, no attributes) that does not read `@main`'s `argv`. -/
def ArgOK (fn : Func) (x : Arg) : Prop :=
  Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {} ∧ ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k x.val = false

theorem keeps_checkCallArgs_avoid {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, ArgOK fn x) →
      Keeps a mm (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧ ∀ v ∈ vs, VAvoid A v)
        (checkCallArgs ρ [] i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Keeps.pure' ⟨[], rfl, by simp⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat, hu⟩ := h _ List.mem_cons_self
    simp only at ho hat hu; subst hat
    unfold checkCallArgs
    rw [show ([] : List ParamAttrs).getD i {} = {} from rfl]
    refine Keeps.bind' (keeps_opdEval_avoid hρ hA o ho hu) fun v hv => ?_
    refine Keeps.bind' (keeps_checkArg_avoid _ hv) fun x hx => ?_
    refine Keeps.bind' (keeps_checkCallArgs_avoid hρ hA (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl, hw⟩ := hx
    obtain ⟨ws, rfl, hws⟩ := hxs
    exact Keeps.pure' ⟨w :: ws, rfl, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact hws u hu⟩

/-- **The arguments of an F4 intrinsic call avoid `A`** (no attributes, no charge, no pending
refusal). -/
theorem keeps_evalCallArgs_avoid (cfg : SemCfg) {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ)
    (hA : AddrsA A a) (args : List Arg) (h : ∀ x ∈ args, ArgOK fn x) :
    Keeps a mm (fun vs => ∀ v ∈ vs, VAvoid A v) (evalCallArgs cfg 0 ρ [] 0 args none : M (List Val)) := by
  unfold evalCallArgs
  refine Keeps.bind' (keeps_checkCallArgs_avoid hρ hA 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind, Equiv.Sim.L.raiseRefused_vals, pure_bind,
    chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Keeps.pure' hvs

/-! ## The intrinsic's run -/

theorem nfRun_accessCopy (move : Prop) [Decidable move] (d s : PPtr) (hs : PAvoid A s) (n : Nat)
    {vol : Bool} :
    NFRun A a mm (fun _ => True) (LHeap.access ‹Who› (CReq.copy move d s n vol) : M Unit) := by
  rw [access_mem, memAccess_copy]
  split
  · exact NFRun.memWrite' _ fun _ h => noFragAt_memmove hs h
  · exact NFRun.memWrite' _ fun _ h => noFragAt_memcpy hs h

theorem nfRun_accessMaskCopied (d s : PPtr) (ur : List Nat) :
    NFRun A a mm (fun _ => True) (LHeap.access ‹Who› (CReq.maskCopied d s ur) : M Unit) := by
  rw [access_mem, memAccess_maskCopied]
  exact NFRun.memWrite' _ fun _ h hN => by cases h; exact noFragAt_maskCopied hN _ _ _

theorem nfRun_accessMemset (d : PPtr) (v : PVal 8) (n : Nat) {vol : Bool} :
    NFRun A a mm (fun _ => True) (LHeap.access ‹Who› (CReq.memset d v n vol) : M Unit) := by
  rw [access_mem, memAccess_memset]
  exact NFRun.memWrite' _ fun _ h => noFragAt_memset h

macro "nf_step" : tactic =>
  `(tactic| refine NFRun.fix_bind (by semwalk (disch := rfl)) (by semwalk (disch := rfl)) fun _ => ?_)

/-- **The run of `llvm.memcpy`/`memmove`/`memset`** without the interpreter cap (`bulk = none`), on
arguments that avoid `A`, keeps `NoFragAt A`: the copy's source pointer avoids `A`. -/
theorem nfRun_intrExec (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg)
    (hb : cfg.bulkLimit = none) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    (hargs : ∀ v ∈ args, VAvoid A v) :
    NFRun A a mm (· = Val.unit) (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  · match args, hargs with
    | [d, s, n, vol], hargs =>
      have hs : VAvoid A s := hargs s (by simp)
      simp only [Intrinsic.exec]
      nf_step
      refine NFRun.keeps_bind' (keeps_asPtr_avoid hs) fun sp hsp => ?_
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        nf_step; nf_step
        refine NFRun.keeps_bind' (keeps_resolveP_avoid hsp _) fun sq hsq => ?_
        nf_step; nf_step; nf_step
        split
        · nf_step; nf_step
          refine NFRun.bind' (nfRun_accessCopy _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          nf_step
          split
          · nf_step; exact NFRun.pure' rfl
          · refine NFRun.bind' (nfRun_accessMaskCopied _ _ _) fun _ mm₂ _ _ => ?_
            nf_step; exact NFRun.pure' rfl
        · refine NFRun.bind' (nfRun_accessCopy _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          nf_step
          simp only [List.isEmpty_nil, ↓reduceIte]
          nf_step; exact NFRun.pure' rfl
      · exact NFRun.throw_bind _
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
      simp only [Intrinsic.exec]; exact NFRun.throw' _
  · match args, hargs with
    | [d, s, n, vol], hargs =>
      have hs : VAvoid A s := hargs s (by simp)
      simp only [Intrinsic.exec]
      nf_step
      refine NFRun.keeps_bind' (keeps_asPtr_avoid hs) fun sp hsp => ?_
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        nf_step; nf_step
        refine NFRun.keeps_bind' (keeps_resolveP_avoid hsp _) fun sq hsq => ?_
        nf_step; nf_step; nf_step
        split
        · nf_step; nf_step
          refine NFRun.bind' (nfRun_accessCopy _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          nf_step
          split
          · nf_step; exact NFRun.pure' rfl
          · refine NFRun.bind' (nfRun_accessMaskCopied _ _ _) fun _ mm₂ _ _ => ?_
            nf_step; exact NFRun.pure' rfl
        · refine NFRun.bind' (nfRun_accessCopy _ _ _ hsq _) fun _ mm₁ _ _ => ?_
          nf_step
          simp only [List.isEmpty_nil, ↓reduceIte]
          nf_step; exact NFRun.pure' rfl
      · exact NFRun.throw_bind _
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
      simp only [Intrinsic.exec]; exact NFRun.throw' _
  · match args with
    | [d, v, n, vol] =>
      simp only [Intrinsic.exec]
      nf_step; nf_step
      split
      · simp only [pure_bind, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
        nf_step; nf_step; nf_step; nf_step
        split
        · nf_step; nf_step
          refine NFRun.bind' (nfRun_accessMemset _ _ _) fun _ mm₁ _ _ => ?_
          exact NFRun.pure' rfl
        · nf_step
          refine NFRun.bind' (nfRun_accessMemset _ _ _) fun _ mm₁ _ _ => ?_
          exact NFRun.pure' rfl
      · exact NFRun.throw_bind _
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; exact NFRun.throw' _

/-- **`beginCall` at an F4 memory-intrinsic call** (`callL4`: `llvm.memcpy`/`memmove`/`memset`, no
attributes, not `tail`) without the interpreter cap keeps `NoFragAt A`, in registers that avoid
`A` but for `argv` (`EnvAvoidL`), a table that avoids `A` (`AddrsA`), at a call that does not read
`argv` (`hu`, `funcL4`'s `argvUnused`). -/
theorem nfRun_beginCall_intr (cfg : SemCfg) (hb : cfg.bulkLimit = none)
    (m : Module) (fn : Func) (ρ : Env) (c : Call) (ha : Bool) (hc : Equiv.Corr.callL4 ha c = true)
    (hci : ∃ i, c.callee = .intrinsic i) (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a)
    (hu : ∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k (.call c) = false) :
    NFRun A a mm (· = .inr Val.unit) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨i, hci⟩ := hci
  subst hci
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hok : ∀ x ∈ args, ArgOK fn x := fun x hx => ⟨(hargs x hx).1.2, (hargs x hx).2,
    fun k hk => by
      have := hu k hk
      simp only [Equiv.Corr.instUsesLoc, Inst.opdTys, Call.opdTys, List.any_append, List.any_map,
        Bool.or_eq_false_iff, List.any_eq_false] at this
      simpa using this.2 x hx⟩
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hi : i = .memcpy ∨ i = .memmove ∨ i = .memset := by
    cases i <;> simp at hcal ⊢
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | ⟨rfl, _⟩ | rfl
    · decide
    · simp at hin
    · decide
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [Equiv.Sim.MemIntrSite.abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := Equiv.Sim.MemIntrSite.argsRefusal_plain [] (fun _ => rfl) 0 args hat
  have hbv : args.any (·.attrs.byval.isSome) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : Call).intrinsicRefusal? = none := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  simp only [beginCall, hrd, hmis, href, hbv, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hR, vaTailTag, pure_bind, hb]
  refine NFRun.keeps_bind' (keeps_evalCallArgs_avoid cfg hρ hA args hok) fun vs hvs => ?_
  refine NFRun.bind' (nfRun_intrExec i vs fty cfg hb hi hvs) fun v mm₁ _ hv => ?_
  subst hv
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind]
  exact NFRun.pure' rfl

end

/-! ## The named hypothesis -/

/-- **`NoFragIntrCase`**: `beginCall` at an F4 call of `llvm.memcpy`/`memmove`/`memset`, in a
reached frame whose registers avoid `A` but for `argv`, with a table that avoids `A`, keeps
`NoFragAt A`. -/
theorem noFragIntrCase : NoFragIntrCase := by
  intro m f args o A hC _ fr _ s _ hN hAA fn c hfe hcb hEA hc hci l r s' hrun
  letI : Who := Who.main
  obtain ⟨b, hb, hi⟩ := hcb
  have hu := UBFreeOracleIndepB.instUsesLoc_argv (UBFreeOracleIndepAReachInit.inF4L_of_setting hC)
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfe)) hb hi
  exact (nfRun_beginCall_intr (A := A) (a := s.addrs) (mm := s.mem) {} rfl m fn fr.env c _ hc hci
    hEA hAA hu o s l (.ok r) s' rfl rfl hrun).2.1 hN

/-! ## Rule 6 -/

/-- A function that is not `@main` (so it has no `argv` level). -/
def fnEx : Func := { (default : Func) with name := "f" }

/-- Instance: `nfRun_beginCall_intr` at `.mem`'s memset site (`memsetCallEx`), `cfg = {}`, with
argv blocks `A = [1]`, the empty table and no registers; every premise is closed. -/
example (mm : Mem) (m : Module) :
    letI : Who := Who.main
    NFRun [1] {} mm (· = .inr Val.unit) (beginCall {} m fnEx #[] memsetCallEx : M (CallTarget ⊕ Val)) :=
  letI : Who := Who.main
  nfRun_beginCall_intr {} rfl m fnEx #[] memsetCallEx true (by decide) ⟨_, rfl⟩
    (fun _ _ h => by simp at h) ⟨by decide, by simp, by simp, by simp, by simp⟩
    (fun _ hk => absurd hk.2.1 (by decide))

/-- The memory of the mutation: block `1` (an argv block) holds a pointer fragment. -/
def memArgvFrag : Mem := Mem.empty.writeBytes 1 0 [.frag Ptr.null 0 0]

/-- It has no fragment outside `A = [1]`. -/
theorem noFragAt_memArgvFrag : NoFragAt [1] memArgvFrag := by
  intro b hb k
  simp only [memArgvFrag, Mem.byteAt_writeBytes]
  split
  · rename_i h; exact absurd (by rw [← h.1]; simp) hb
  · simp [Mem.empty, Mem.byteAt, NotFrag, Byte.poison]

/-- Mutation: copying the bytes of a source **in** `A` (block `1`, the live arm of `Mem.bytesOf`)
into block `2` puts a fragment outside `A`, so `notFrag_bytesOf` (and `noFragAt_memcpy`'s `PAvoid`
premise) needs the source to avoid `A`. -/
theorem not_noFragAt_copyArgv :
    ¬ NoFragAt [1] (memArgvFrag.writeBytes 2 0 (memArgvFrag.readBytes 1 0 1)) := by
  intro h
  have := h 2 (by decide) 0
  simp [memArgvFrag, Mem.byteAt_writeBytes, Mem.readBytes, NotFrag] at this

end Equiv.Whole.UBFreeOracleIndepANoFragIntr
