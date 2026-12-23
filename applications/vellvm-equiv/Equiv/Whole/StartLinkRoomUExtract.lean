import Equiv.Whole.StartLinkRoomULock
import Equiv.Whole.RelF4
import Equiv.Whole.WalkSideF4
import Equiv.Sim.InstrF3
import Equiv.Whole.RelF3Excused

/-!
# Extraction at an `alloca` (RoomU step 1, last link)

`ExtractAllocaMid` (to prove, as `extractAllocaMid`) reads the conclusion of
`StartLinkRoomULock.reachL_lockPair_stmt` off the F4 lock's mid-block relation at an `alloca`:
`RelF4.MidBlockF4At … (some x) lb b isp isr ρ s` with `b.insts[isp.length]? = some (.alloca …)`.
`StartLinkRoomUChain`'s `FrameF4At` carries exactly this (`MidF4R` at `fr.blk`, `isp.length = fr.pc`,
`fr.env`, the configuration's state), so the chain's extraction is this lemma after unpacking.

Route:
* `b.insts = isp ++ isr` puts the `alloca` at the head of `isr`; `CodeRel m _ rest isr` gives
  `rest`'s head `((IId id, INSTR_Alloca dt anns), md)` and `InstRel.alloca` (Corr/Defs.lean:856):
  `TyRel dt t`, `CountRel … (find_option ann_num_elements anns) cw count`, `AlignRel anns [t.prefAlign] al`.
* `RelF3.PosAt (some x) … rest … st`: `x.top.code = rest`, `x.st = st`.
* `InF4 p` (F4's `allocaAnnD`, `FragmentF3.numElems_none` :1314, as in `inst_ok3` :1332-1335) at
  `d` (`HeadF1`: `q.m_definitions[cl.f]? = some d`) gives `find_option ann_num_elements anns = none`,
  hence `CountRel.none` (`cw = 32`, `count = .const (.int 32 1)`) and `AllocaCount … 1`.
* `TyRel` gives `StoreSizeAgree dt t`; `AlignRel` against `declAlign` gives the align link.
* `MemF3 μ st.1 s.mem`: `.inv.rel`, `.inv.wf`, `.sb`, `.nc`.
-/
open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
namespace Equiv.Whole.StartLinkRoomUChain
open Equiv.Whole.RunHypF3 (FTab VPos AllocaCount declAlign)
open Equiv.Corr (FnWit VDef)
set_option autoImplicit false
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
/-- **The extraction at an `alloca`**: the F4 lock's mid-block relation at a block whose next
instruction is an `alloca` gives `reachL_lockPair_stmt`'s conclusion at `x` and LLVM2Lean's state `s`. -/
def ExtractAllocaMid : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue) (o : Orc)
    (μ : Equiv.Bridge.MemMap) (w : FnWit) (d : VDef) (cv : Equiv.Whole.GlueF1.SegV)
    (cl : Equiv.Whole.GlueF1.SegL) (x : VPos) (lb : Label) (b : Block) (isp isr : List Inst)
    (ρ : Env) (s : St) (t : Ty) (cw : Nat) (count : Opd) (al : Nat) (sd : Bool),
    Equiv.Fragment.InF4 p →
    Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl →
    Equiv.Whole.RelF4.MidBlockF4At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (Equiv.Whole.RelF4.InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    b.insts[isp.length]? = some (.alloca t cw count al sd) →
    ∃ (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp),
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c ∧
      AllocaCount F anns x.st 1 ∧
      cw = 32 ∧ count = .const (.int 32 1) ∧
      Equiv.Ops.StoreSizeAgree dt t ∧
      ((declAlign dt anns).toNat ≤ Equiv.Ops.PlaceOk.B → IR.alignOr t al ≤ Equiv.Ops.PlaceOk.B) ∧
      Equiv.Bridge.MemRel μ x.st.1 s.mem ∧ s.mem.Wf ∧
      Equiv.Ops.LiveBound.SizeBound μ s.mem ∧ Equiv.Ops.LiveBound.NoCopy s.mem

/-- An F4 `alloca`'s explicit alignment (`allocaAnnD`: `align a` only, `a` a power of two) is not 0. -/
theorem alignAnn_ne_zero {anns : List (annotation dtyp)} (h : anns.all Equiv.Corr.allocaAnnD = true)
    {y : int_syntax} (hy : Vellvm.Utils.ListUtil.find_option ann_align anns = some y) :
    Equiv.Corr.litInt y ≠ 0 := by
  induction anns with
  | nil => cases hy
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases a <;> simp only [Equiv.Corr.allocaAnnD, Bool.false_eq_true, false_and] at h
    rename_i z
    simp only [Vellvm.Utils.ListUtil.find_option, ann_align, Option.some.injEq] at hy
    subst hy
    have h1 := h.1
    simp only [Equiv.FragX.pow2Le32, List.any_eq_true, List.mem_range, beq_iff_eq] at h1
    obtain ⟨i, -, hi⟩ := h1
    have hp : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
    unfold Equiv.FragX.litInt at hi
    unfold Equiv.Corr.litInt
    omega

/-- **`ExtractAllocaMid` holds.** `CodeRel`'s head is `InstRel.alloca`; `InF4` (via `lower_F4`,
`WalkSideF4.instrOk_walk4`) gives `memTyD dt` and `allocaAnnD`, so no `num_elements`
(`numElems_none`, `CountRel.none`) and `LayEq dt t` (`LayoutMemTy.good`); the align link is
`AlignRel` against `declAlign` (an explicit `align` is a nonzero power of two, `alignAnn_ne_zero`;
none is `prefAlign t ≤ max 8 abiAlign`); `MemF3` gives the memory facts. -/
theorem extractAllocaMid : ExtractAllocaMid := by
  intro p ws m F genv o μ w d cv cl x lb b isp isr ρ s t cw count al sd hp hH hM hat
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, -, -, -, -, hMF, -, -, -, -, -,
    -, hpos, -⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hins] at hat
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hat
  cases hCR with
  | nil => simp at hat
  | cons hI hmd hCR' =>
  rename_i id ins md c iL isr'
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
  subst hat
  cases hI with
  | op he => cases he
  | alloca ht hann hcount hal =>
  rename_i x0 dt anns
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hF := Equiv.Whole.WalkSideF4.instrOk_walk4 hD hH hvb hcodeV
  have hok : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
    simpa only [Equiv.Corr.instrOkD4, Bool.and_eq_true] using hF
  have hne := Equiv.Corr.numElems_none hok.2
  rw [hne] at hcount
  cases hcount
  obtain ⟨t', ht', hlay, -⟩ := Equiv.Ops.LayoutMemTy.good dt
    (Equiv.Whole.RelF3Excused.byteTy_of_memTyD dt hok.1)
  have htt : t' = t := by
    rw [Equiv.Bridge.toTy?_eq_some_iff.mpr ht] at ht'; exact (Option.some.inj ht').symm
  subst htt
  refine ⟨x0, dt, anns, md, c, hcx, ?_, rfl, rfl, hlay.1, ?_, ?_, hMF.inv.wf, hMF.sb, hMF.nc⟩
  · unfold AllocaCount; rw [hne]
  · intro hA
    unfold Equiv.Corr.AlignRel at hal
    unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment at hA
    have hB : (8 : Nat) ≤ Equiv.Ops.PlaceOk.B := by decide
    have hpl := Equiv.Sim.InstrF3.prefAlign_le t'
    have hnz := fun y => @alignAnn_ne_zero anns hok.2 y
    revert hal hA hnz
    cases Vellvm.Utils.ListUtil.find_option ann_align anns with
    | some y =>
      intro hal hA hnz
      have hy0 := hnz y rfl
      simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
        Vellvm.Semantics.Attributes.denote_int_syntax] at hA
      simp only [Equiv.Corr.litInt] at hal hy0
      have hpos : al ≠ 0 := by omega
      simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
      omega
    | none =>
      intro hal hA _
      simp only [List.mem_singleton] at hal
      subst hal
      simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_none] at hA
      rw [hlay.2] at hA
      unfold LLVM2Lean.IR.alignOr
      split <;> omega
  · rw [hst]; exact hMF.inv.rel
end Equiv.Whole.StartLinkRoomUChain
