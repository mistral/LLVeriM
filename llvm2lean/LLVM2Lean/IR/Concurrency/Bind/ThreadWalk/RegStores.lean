import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.RegPtrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAll

/-!
# Stores through registers and the thread library's stores hit no global's block

The signature `sig_store_any` with the accessed pointer's block tied to the pointer operand's
value: a register holding `.ptr (.val q₀)` is accessed at `q₀`, poison accesses nothing; a register
`MadeAfter` the set-up (`RegPtrs`) or `null` names no global's block (`ne_global_of_madeAfter`)
(`regStore_apart`, `cstStore_apart`). The thread library's answers store through a pointer the
register invariant holds (`AnsPtrsIn`), so through no global's block either (`ansStores_apart`).
`Const.hasGlobal` is defined here; `ThreadWalk/Mix.lean` imports this file.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR

mutual
/-- **A constant names a global's address** somewhere inside it (an aggregate's element, a
constant expression's operand). -/
def Const.hasGlobal : Const → Bool
  | .global _ _ => true
  | .vec _ cs | .arr _ cs | .struct _ cs => Const.hasGlobalList cs
  | .bin _ _ _ a b => a.hasGlobal || b.hasGlobal
  | .cast _ _ _ _ c => c.hasGlobal
  | .gep _ _ b is => b.hasGlobal || Const.hasGlobalList is
  | _ => false
/-- Some constant of the list names a global's address. -/
def Const.hasGlobalList : List Const → Bool
  | [] => false
  | c :: cs => c.hasGlobal || Const.hasGlobalList cs
end

end LLVM2Lean.IR

namespace LLVM2Lean.IR.ThreadWalk

namespace Acc
section S3
variable {pk : Pick} {w : Who}

/-- **The guessing heap's store through a pointer `P` allows**: nothing (poison), or the store's
views at some `q` whose block `P` allows. -/
theorem S3_access_store_in {P : BlockId → Prop} (sp : AccSpace) (t : Ty) (pp : PPtr) (v : Val)
    (al : Nat) (ao : Option Atomic) (hn : t.storeSize ≤ 2 ^ 64) (hpp : pp.In P)
    (s : StG (GMem pk)) :
    SigP (fun vs => vs = [] ∨ ∃ q, vs = accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)) ∧ P q.blk)
      (LHeap.access (H := GMem pk) w (.store sp t pp v al ao)) s := by
  cases pp
  case val q =>
    exact SigP.mono (SigP.of_sigAt (access_store_sig sp t q v al ao hn s))
      fun vs h => Or.inr ⟨q, h, hpp⟩
  case noprov => exact False.elim hpp
  case poison =>
    refine SigP.mono (SigP.of_quiet ?_) fun vs h => Or.inl h
    rw [access_gmem]
    unfold gOrdered
    refine OpsAt.bind (quiet_of_sigAt_nil (gRoots_sigAt' (Q := fun _ _ => True)
      (sigAt_of_ops (R := fun _ _ => True) ?_))) fun _ _ _ _ _ =>
        OpsAt.bind (quiet_of (ordered_keeps _)) fun _ _ _ _ _ => OpsAt.pure _
    show QuietAt (@gWrite pk w _ (.store sp t _ v al ao)) s
    unfold gWrite
    simp only [CReq.labelsIn, List.forIn_nil]
    semwalk (disch := first | rfl | trivial | exact quiet_of (by kwalk))

/-- **The frame step at a `store` whose pointer operand evaluates to a pointer `P` allows**
(`fnStep_store_any` with the block): nothing, or the store's views at some `q` whose block `P`
allows. `hp`: the operand's value, the same from every state, is no pointer or one in `P`. -/
theorem S3_fnStep_store_in {P : BlockId → Prop} {m : Module} {fr : FnFrame} {t : Ty} {v p : Opd}
    {al : Nat} {ao : Option Atomic} {sp : AccSpace} (s : StG (GMem pk))
    (hi : InstAt m fr (.store t v p al false ao sp)) (hn : t.storeSize ≤ 2 ^ 64)
    (hp : ∀ s' : StG (GMem pk), ∃ r, (∀ o,
        (p.eval fr.env : MG (GMem pk) Val).run o s' = .ret [] (r, s')) ∧
      ∀ pp, r = .ok (.ptr pp) → pp.In P) :
    SigP (fun vs => vs = [] ∨ ∃ q, vs = accViews q t.storeSize true false (AccMode.ofAtomic ao)
        (grpOf (Concurrency.Tid.enc w.tid) (s.mem.mem.grp + 1)) ∧ P q.blk)
      (fnStep (H := GMem pk) {} m fr) s := by
  obtain ⟨fn, bk, hfn, hb, hi⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (checkInstEffect_keeps _ _) fun ⟨ur, pz⟩ s₁ h₁ => ?_
  refine SigP.bind_quiet ?_ fun _ _ _ _ _ => quiet_of (by kwalk)
  simp only [Inst.exec]
  rw [← grp_of_KA h₁]
  refine sigP_keep_bind ⟨[], Or.inl rfl⟩ (Opd.eval_keeps _ _) fun vv s₂ h₂ => ?_
  rw [← grp_of_KA h₂]
  obtain ⟨r, hr, hrp⟩ := hp s₂
  cases r with
  | error e =>
    exact SigP.mono (SigP.of_sigAt (V := []) (Q := fun _ _ => True)
      (sigAt_err_bind fun o => ⟨e, hr o⟩)) fun vs h => Or.inl h
  | ok a =>
    refine sigP_of_run_bind hr ?_
    cases a with
    | ptr pp =>
      refine sigP_of_run_bind (fun _ => rfl) ?_
      cases pp with
      | noprov => exact False.elim (hrp _ rfl)
      | val q =>
        refine sigP_of_run_bind (fun _ => rfl) ?_
        exact SigP.bind_quiet (S3_access_store_in _ _ _ _ _ _ hn (hrp _ rfl) s₂)
          fun _ _ _ _ _ => OpsAt.pure _
      | poison =>
        refine sigP_of_run_bind (fun _ => rfl) ?_
        exact SigP.bind_quiet (S3_access_store_in _ _ _ _ _ _ hn (hrp _ rfl) s₂)
          fun _ _ _ _ _ => OpsAt.pure _
    | _ =>
      exact SigP.mono (SigP.of_sigAt (V := []) (Q := fun _ _ => True)
        (sigAt_err_bind fun o => ⟨_, rfl⟩)) fun vs h => Or.inl h

end S3
end Acc

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

section S3Kinds
variable {pick : Pick} {m : Module} {f₀ : FnId} {i : Tid} {th : ThrG pick}

/-- **A plain `store` through an operand whose value, the same from every state, is no pointer
or one in `P`**: nothing, or the store's views at some `q` whose block `P` allows (`sig_store_any`
with the block). -/
theorem S3_sig_store_in {P : BlockId → Prop} {fr : FnFrame} {st : List CallFrame} {t : Ty}
    {v p : Opd} {al : Nat} {ao : Option Atomic} {sp : AccSpace}
    (hsp : m.spawns = true) (hat : AtFrame th fr st)
    (hi : InstAt m fr (.store t v p al false ao sp)) (hn : t.storeSize ≤ 2 ^ 64)
    (hp : ∀ (_w : Who) (s' : StG (GMem pick)), ∃ r, (∀ o,
        (p.eval fr.env : MG (GMem pick) Val).run o s' = .ret [] (r, s')) ∧
      ∀ pp, r = .ok (.ptr pp) → pp.In P) :
    MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
      vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧ P q.blk := by
  refine moveSigP_of_step sm race obs hat (stepSigP_of_tstepT sm race obs hsp fun x =>
    nxSigP_mach sm race obs ⟨[], Or.inl rfl⟩ rfl ?_)
  exact Acc.sigP_map (Acc.S3_fnStep_store_in _ hi hn (hp _))

/-- The registers of the running frame hold pointers `MadeAfter` the set-up (`RegPtrs`). -/
theorem S3_regs_in {N : Nat} {fr : FnFrame} {st : List CallFrame} (hR : RegPtrs m i N th)
    (hat : AtFrame th fr st) :
    ∀ (l : Nat) (pp : PPtr), fr.env[l]? = some (.ptr pp) → pp.In (MadeAfter i N) := by
  have h := hR
  unfold RegPtrs at h
  rw [hat] at h
  exact h (.fn fr) List.mem_cons_self

/-- **A store through a register hits no global's block** (`sig_store_any` with the block, from the
register invariant). `hG` and `hR` are stated on `th.own` (which keeps `th`'s state and status), as
`MixJPost pick m i th.own` gives them. -/
theorem regStore_apart (hsp : m.spawns = true) {N : Nat}
    (hG : GlobalsBelow th.own.st.addrs.globals N) (hR : RegPtrs m i N th.own) :
    ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (l : Nat) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.loc l) al false ao sp) → t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk := by
  intro fr st t v l al ao sp hat hi hn
  have hG : GlobalsBelow th.st.addrs.globals N := hG
  have hreg := S3_regs_in (th := th) hR hat
  refine MoveSigP.mono sm race obs
    (S3_sig_store_in sm race obs (P := MadeAfter i N) hsp hat hi hn ?_) ?_
  · intro _ s'
    cases hl : fr.env[l]? with
    | none =>
      exact ⟨.error (.illFormed "operand: level out of scope"),
        fun o => by simp only [Opd.eval, hl]; rfl, fun pp h => nomatch h⟩
    | some x =>
      exact ⟨.ok x, fun o => by rw [Opd.eval_loc hl]; rfl,
        fun pp h => hreg l pp (by cases h; exact hl)⟩
  · rintro vs (h | ⟨q, h, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, h, ne_global_of_madeAfter hG hq⟩

/-- Under `PtrsFromAlloca`, a store's constant pointer operand naming no global is `null`. -/
theorem S3_cst_null (hp : m.PtrsFromAlloca f₀ = true) {fr : FnFrame} {t : Ty} {v : Opd}
    {c : Const} {al : Nat} {ao : Option Atomic} {sp : AccSpace}
    (hi : InstAt m fr (.store t v (.const c) al false ao sp)) (hc : c.hasGlobal = false) :
    ∃ ty, c = .null ty := by
  obtain ⟨fn, bk, hfn, hb, hi'⟩ := hi
  have hok := ((pfa_block hp hfn hb).2.1 _ (by
    first
      | exact Array.mem_of_getElem? hi'
      | exact List.mem_of_getElem? hi')).2
  simp only [Inst.regOk] at hok
  cases c <;> simp_all [Opd.accPtrOk, Const.hasGlobal]

/-- **A store through a constant that names no global hits no global's block**: under
`PtrsFromAlloca` the constant is `null` (`Opd.accPtrOk`), whose block `0` is no global's. `hG`
is stated on `th.own`, as `MixJPost pick m i th.own` gives it. -/
theorem cstStore_apart (hsp : m.spawns = true) (hp : m.PtrsFromAlloca f₀ = true) {N : Nat}
    (hG : GlobalsBelow th.own.st.addrs.globals N) :
    ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (c : Const) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.const c) al false ao sp) → c.hasGlobal = false →
      t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk := by
  intro fr st t v c al ao sp hat hi hc hn
  have hG : GlobalsBelow th.st.addrs.globals N := hG
  obtain ⟨ty, rfl⟩ := S3_cst_null hp hi hc
  refine MoveSigP.mono sm race obs
    (S3_sig_store_in sm race obs (P := MadeAfter i N) hsp hat hi hn ?_) ?_
  · intro _ s'
    exact ⟨.ok (.ptr (.val Ptr.null)), fun o => rfl, fun pp h => by
      cases h; exact Or.inl rfl⟩
  · rintro vs (h | ⟨q, h, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, h, ne_global_of_madeAfter hG hq⟩

/-- The consumer's shape: `MixJPost`'s components pass directly. -/
example (hsp : m.spawns = true) (hp : m.PtrsFromAlloca f₀ = true) {N : Nat}
    (h : GlobalsBelow th.own.st.addrs.globals N ∧ RegPtrs m i N th.own) :
    ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (l : Nat) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.loc l) al false ao sp) → t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk :=
  have _ := cstStore_apart sm race obs (i := i) hsp hp h.1
  regStore_apart sm race obs hsp h.1 h.2

end S3Kinds


/-! ## The thread library's stores -/

section Ans
variable {pick : Pick} {m : Module}

/-- **The thread library's answers store through no global's block**: for thread `th` at an
answer, a pointer `q` the answer stores through: `e.args = .ptr (.val q) :: rest` for `created`
and `failed`, `e.args = [t₀, .ptr (.val q)]` with `q ≠ null` for `joined`. -/
def AnsStoresApart (th : ThrG pick) : Prop :=
  ∀ (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) (q : Ptr),
    th.status = .run (.answer a e st) →
    (((∃ n, a = .created n) ∨ a = .failed) ∧ ∃ rest, e.args = .ptr (.val q) :: rest) ∨
      ((∃ r, a = .joined r) ∧ (∃ t₀, e.args = [t₀, .ptr (.val q)]) ∧ q ≠ Ptr.null) →
    ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk

/-- **The thread library's answers store through no global's block**: the pointer an
answer stores through is one the register invariant holds (`AnsPtrsIn`), `MadeAfter` the set-up.
Stated on `th.own`, as `MixJPost pick m i th.own` gives the components. -/
theorem ansStores_apart {i : Tid} {N : Nat} {th : ThrG pick}
    (hG : GlobalsBelow th.own.st.addrs.globals N) (hR : RegPtrs m i N th.own) :
    AnsStoresApart th := by
  intro a e st q hat hcase g p hp
  have hG' : GlobalsBelow th.st.addrs.globals N := hG
  have h : StatusAll (ctlPtrs m (MadeAfter i N)) th.status := hR
  rw [hat] at h
  have hA : AnsPtrsIn (MadeAfter i N) a e := h.1
  rcases hcase with ⟨ha, rest, he⟩ | ⟨ha, ⟨t₀, he⟩, -⟩
  · exact ne_global_of_madeAfter hG' (hA.1 ha (.val q) (by rw [he]; rfl)) g p hp
  · exact ne_global_of_madeAfter hG' (hA.2 ha (.val q) (by rw [he]; rfl)) g p hp

end Ans

/-! ## The block-kind route (`StackBlk`, `GlobalsKind`, `RegPtrsK`) -/

section KindsS
variable {pick : Pick} {m : Module} {f₀ : FnId} {i : Tid} {th : ThrG pick}

/-- **A store through a register hits no global's block**, block-kind route. -/
theorem regStore_apartK (hsp : m.spawns = true) (hG : GlobalsKind th.own.st.addrs.globals)
    (hR : RegPtrsK m th.own) :
    ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (l : Nat) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.loc l) al false ao sp) → t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk := by
  intro fr st t v l al ao sp hat hi hn
  have hG : GlobalsKind th.st.addrs.globals := hG
  have hreg : ∀ (l : Nat) (pp : PPtr), fr.env[l]? = some (.ptr pp) → pp.In StackBlk := by
    have h : StatusAll (ctlPtrs m StackBlk) th.status := hR
    rw [hat] at h
    exact h (.fn fr) List.mem_cons_self
  refine MoveSigP.mono sm race obs
    (S3_sig_store_in sm race obs (P := StackBlk) hsp hat hi hn ?_) ?_
  · intro _ s'
    cases hl : fr.env[l]? with
    | none =>
      exact ⟨.error (.illFormed "operand: level out of scope"),
        fun o => by simp only [Opd.eval, hl]; rfl, fun pp h => nomatch h⟩
    | some x =>
      exact ⟨.ok x, fun o => by rw [Opd.eval_loc hl]; rfl,
        fun pp h => hreg l pp (by cases h; exact hl)⟩
  · rintro vs (h | ⟨q, h, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, h, ne_global_of_stack hG hq⟩

/-- **A store through a constant that names no global hits no global's block**, block-kind
route: the constant is `null` (`Opd.accPtrOk`). -/
theorem cstStore_apartK (hsp : m.spawns = true) (hp : m.PtrsFromAlloca f₀ = true)
    (hG : GlobalsKind th.own.st.addrs.globals) :
    ∀ (fr : FnFrame) (st : List CallFrame) (t : Ty) (v : Opd) (c : Const) (al : Nat)
      (ao : Option Atomic) (sp : AccSpace), AtFrame th fr st →
      InstAt m fr (.store t v (.const c) al false ao sp) → c.hasGlobal = false →
      t.storeSize ≤ 2 ^ 64 →
      MoveSigP sm race obs pick m i th fun vs => vs = [] ∨ ∃ q,
        vs = accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1) ∧
        ∀ (g : GlobalId) (p : Ptr), th.st.addrs.globals[g]? = some p → p.blk ≠ q.blk := by
  intro fr st t v c al ao sp hat hi hc hn
  have hG : GlobalsKind th.st.addrs.globals := hG
  obtain ⟨ty, rfl⟩ := S3_cst_null hp hi hc
  refine MoveSigP.mono sm race obs
    (S3_sig_store_in sm race obs (P := StackBlk) hsp hat hi hn ?_) ?_
  · intro _ s'
    exact ⟨.ok (.ptr (.val Ptr.null)), fun o => rfl, fun pp h => by
      cases h; exact Or.inl rfl⟩
  · rintro vs (h | ⟨q, h, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, h, ne_global_of_stack hG hq⟩

/-- **The thread library's answers store through no global's block**, block-kind route. -/
theorem ansStores_apartK (hG : GlobalsKind th.own.st.addrs.globals) (hR : RegPtrsK m th.own) :
    AnsStoresApart th := by
  intro a e st q hat hcase g p hp
  have hG' : GlobalsKind th.st.addrs.globals := hG
  have h : StatusAll (ctlPtrs m StackBlk) th.status := hR
  rw [hat] at h
  have hA : AnsPtrsIn StackBlk a e := h.1
  rcases hcase with ⟨ha, rest, he⟩ | ⟨ha, ⟨t₀, he⟩, -⟩
  · exact ne_global_of_stack hG' (hA.1 ha (.val q) (by rw [he]; rfl)) g p hp
  · exact ne_global_of_stack hG' (hA.2 ha (.val q) (by rw [he]; rfl)) g p hp

end KindsS

end LLVM2Lean.IR.ThreadWalk
