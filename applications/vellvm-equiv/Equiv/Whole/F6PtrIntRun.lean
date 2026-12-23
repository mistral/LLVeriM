import Equiv.Whole.F6PtrMixRun
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.RelF4Walk

/-!
# F6 StoreInRange, instance at every reached position: `ptrint_ok.ll`

`ptrint_ok.ll` is one block:
`%x = alloca i32`, `store i32 42, ptr %x`, `%i = ptrtoint ptr %x to i128`, `%h = lshr i128 %i, 64`,
`%r = trunc i128 %h to i32`, `ret i32 %r`. `F6Mutations.ptrint_ok_ptrtoint_ok` shows that the
`ptrtoint` is reached and is not `BadPtrIntRange`. This file proves the clause itself,
`StoreInRange ptrint_okP`: both arms (`¬ BadStoreRange`, `¬ BadPtrIntRange`) at **every** `Reach6`
position.

The proof is a run invariant (`Inv`) over F6's machine:
* the call stack is empty, the terminator is the block's `ret`, and the code is the block's code
  from some index `k ≤ 5` on;
* at `k = 0` (the entry), the keys of Vellvm's memory are below `lowBound + 13`
  (`F6Mutations.keysBelow_va`, as in `reach6_main0_entry`);
* at `k = 1, 2`, `%x` is bound to a pointer whose address is in `[0, 2^64)`. The `alloca`
  (`RelF4.alloca_run_inv`) puts `%x` at the next key, in `(0, lowBound + 17]`. The `store`
  (`RelF4.store_run_inv`) keeps the locals.

Every step from an `Inv` position is the block's next instruction (`RunHypF3Ctl.vstep_instr_inv`;
no instruction is a call or a library call, so `LibCallStep` cannot fire). After the 5
instructions there is no step: the code is empty, the terminator is `ret` and the call stack is
empty (`vstep_ret_nil`). The entry is `VMainEntry` of the module's only definition, with
`PinF4`'s arguments.

At a reached position, the only `store` is the `i32 42` one at `k = 1`, which has no pointer leaf.
The only `ptrtoint` is at `k = 2`, where `%x`'s value is in range (`EvalTo.det`). No new step
lemma is needed. Standard axioms only.
-/

namespace Equiv.Whole.F6PtrIntRun
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 c42)
open Equiv.Whole.F6Mutations (poDf poB0 p2i128x iId po_facts modF4_po lowBound_po keysBelow_va)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The block -/

set_option maxRecDepth 10000 in
/-- `ptrint_ok.ll`'s block: the five instructions and the `ret`. -/
theorem po_code : ∃ (mdA mdS mdP : List (metadata dtyp)) (iH iR : VInstrT), poB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId iId, p2i128x), mdP), iH, iR] ∧
    (∃ id b t e1 e2 md, iH = ((id, INSTR_Op (OP_IBinop b t e1 e2)), md)) ∧
    (∃ id cv t e t' md, iR = ((id, INSTR_Op (OP_Conversion (CONV_Pure cv) t e t')), md)) ∧
    ∃ iid t op md, poB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, _, rfl, ⟨_, _, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, rfl⟩, _, _, _, _, rfl⟩

/-- No instruction of the block is a call, an intrinsic or a library call. -/
theorem po_noCall : ∀ i ∈ poB0.blk_code, isCall i = false ∧ GlueF4.libIntr? i = none ∧
    GlueF4.libIO? (lower ptrint_okP) i = false := by
  obtain ⟨mdA, mdS, mdP, iH, iR, hblk, ⟨_, _, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, rfl⟩, -⟩ := po_code
  rw [hblk]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The run invariant -/

/-- `%x` is bound to a pointer whose address is in `[0, 2^64)`. -/
def XLoc (s : FusedS) : Prop :=
  ∃ a : Vellvm.Semantics.Interfaces.Pointer.ptr,
    Maps.lookup xId (locals s) = some (DVALUE_Base (DVALUE_Pointer a)) ∧ 0 ≤ a.1.toInt ∧ a.1.toInt < 2 ^ 64

/-- **The run invariant** (module docstring). -/
def Inv (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.term = poB0.blk_term ∧ ∃ k, k ≤ 5 ∧ x.top.code = poB0.blk_code.drop k ∧
    (k = 0 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower ptrint_okP) + 13)) ∧
    (k = 1 ∨ k = 2 → XLoc x.st)

set_option maxRecDepth 10000 in
/-- The `alloca` binds `%x` to the next key at alignment 4, which is in range. -/
theorem xloc_alloca {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS}
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower ptrint_okP) + 13))
    (hr : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), md) va) s () s') : XLoc s' := by
  obtain ⟨σ', v, hm, rfl⟩ := Equiv.Whole.RelF4.alloca_run_inv F xId i32 [al4] md va s s' rfl rfl hr
  have he : Vellvm.Semantics.Attributes.explicit_alignment [al4] = some 4 := rfl
  rw [he, Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hm
  injection hm with hm
  injection hm with _ hv
  subst hv
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hlb := lowBound_po
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk
  have e : Equiv.Ops.memV s.1 = s.1.state_memory_stack.Memory_stack_memory := rfl
  rw [e] at hnk
  refine ⟨_, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_, ?_⟩
  · have := hnk.1; dsimp only; omega
  · have := hnk.2; dsimp only; omega

set_option maxRecDepth 10000 in
/-- The `store i32 42, ptr %x` keeps the locals. -/
theorem xloc_store {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS} (hx : XLoc s)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), md) va)
      s () s') : XLoc s' := by
  obtain ⟨a, hl, h0, h1⟩ := hx
  obtain ⟨w, hw⟩ : ∃ w, Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some i32) c42 = some w :=
    ⟨_, rfl⟩
  obtain ⟨σ', -, rfl⟩ := Equiv.Whole.RelF4.store_run_inv F 0 i32 ptrT c42 (EXP_Ident (ID_Local xId)) [al4] md va
    s s' w (DVALUE_Base (DVALUE_Pointer a)) rfl hw hl hr
  exact ⟨a, hl, h0, h1⟩

set_option maxRecDepth 10000 in
/-- **`Inv` is kept by F6's steps.** -/
theorem inv_step {F : FTab} {x y : VPos} (hx : Inv x) (h : VStep6 (lower ptrint_okP) F x y) : Inv y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hcs, hterm, k, hk, hcode, h0, h12⟩ := hx
  simp only at hcs hterm hcode h0 h12
  subst hcs
  obtain ⟨mdA, mdS, mdP, iH, iR, hblk, -, -, iid, tr, opr, mdr, hret⟩ := po_code
  cases hc : fr.code with
  | nil =>
    exfalso
    rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, -⟩, -⟩
    · exact Equiv.Whole.RunHypF3Ctl.vstep_ret_nil hc iid tr opr mdr (hterm.trans hret) hs
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | cons i c =>
    have hi : i ∈ poB0.blk_code := List.mem_of_mem_drop (by rw [← hcode, hc]; exact List.mem_cons_self)
    obtain ⟨hnc, hni, hnio⟩ := po_noCall i hi
    rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, hok⟩, -⟩
    · obtain ⟨s', log', rfl, hr, -⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hnc hs
      have hc' : c = poB0.blk_code.drop (k + 1) := by
        rw [← List.tail_drop, ← hcode, hc]; rfl
      have hk' : k + 1 ≤ 5 := by
        have hlen : poB0.blk_code.length = 5 := by rw [hblk]; rfl
        have : (poB0.blk_code.drop k).length ≠ 0 := by rw [← hcode, hc]; simp
        rw [List.length_drop, hlen] at this
        omega
      refine ⟨rfl, hterm, k + 1, hk', hc', fun h => absurd h (by omega), fun h1 => ?_⟩
      rw [hblk] at hcode
      rcases k with _ | _ | k
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact xloc_alloca (h0 rfl) hr
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact xloc_store (h12 (.inl rfl)) hr
      · omega
    · exfalso
      cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' hn =>
        rw [hc] at hc'; cases hc'; rw [hni] at hn; cases hn
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' =>
        rw [hc] at hc'; cases hc'
        have := hok _ _ hc hni
        rw [hnio] at this; cases this

theorem inv_steps {F : FTab} {x y : VPos} (hx : Inv x) (h : VSteps6 (lower ptrint_okP) F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (inv_step hx h1)

set_option maxRecDepth 10000 in
/-- **Every reached position of `ptrint_ok.ll` satisfies `Inv`.** -/
theorem reach_inv {F : FTab} {x : VPos} (h : Reach6 ptrint_okP F x) : Inv x := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, hV, -, -, ha⟩ := h
  refine inv_steps ?_ hs
  obtain ⟨hdf, -, hfind, hargs, -⟩ := po_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_ptrint_ok, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args poDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_po (by rw [lower_ptrint_ok]; decide +kernel) hV
  refine ⟨rfl, rfl, 0, by omega, rfl, fun _ => ?_, fun h => by omega⟩
  exact keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

/-! ## StoreInRange -/

set_option maxRecDepth 10000 in
/-- **Instance** (StoreInRange, both arms): `ptrint_ok.ll` satisfies the
clause at every `Reach6` position. Its only `store` (`i32 42`) has no pointer leaf. At its only
`ptrtoint ptr %x to i128`, `%x`'s address is in `(0, lowBound + 17] ⊆ [0, 2^64)`. -/
theorem storeInRange_ptrint_ok : StoreInRange ptrint_okP := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -, h12⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdP, iH, iR, hblk, ⟨idH, bH, tH, e1H, e2H, mdH, rfl⟩,
    ⟨idR, cvR, tR, eR, tR', mdR, rfl⟩, -⟩ := po_code
  rw [hblk] at hcode
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c, v, a, hc, hev, hav, -⟩
    rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | omega
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | skip
    -- `k = 1`: the `store i32 42`
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
    obtain ⟨dv, hdv, hpl⟩ : ∃ dv, atomVal (locals x.st) (some i32) c42 = some dv ∧ ptrLeaves dv = [] :=
      ⟨_, rfl, rfl⟩
    have hev' : EvalTo F (some i32) c42 x.st dv := fun r _ k => VRun_atom r _ _ k _ dv hdv
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev', hpl] at hav
    cases hav
  · rintro ⟨id, t, e, sz, md, c, a, hc, -, hev, hnr⟩
    rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | omega
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
          instr.INSTR_Op.injEq, exp.OP_Conversion.injEq] at hcode; done)
      | skip
    -- `k = 2`: the `ptrtoint ptr %x to i128`
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Op.injEq, exp.OP_Conversion.injEq] at hcode
    obtain ⟨⟨⟨-, ⟨-, rfl, rfl, -⟩⟩, -⟩, -⟩ := hcode
    obtain ⟨a', hl, h0, h1⟩ := h12 (.inr rfl)
    have hev' : EvalTo F (some ptrT) (EXP_Ident (ID_Local xId)) x.st (DVALUE_Base (DVALUE_Pointer a')) :=
      fun r _ k => VRun_atom r _ _ k _ _ hl
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev'
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this
    exact hnr ⟨h0, h1⟩

end Equiv.Whole.F6PtrIntRun
