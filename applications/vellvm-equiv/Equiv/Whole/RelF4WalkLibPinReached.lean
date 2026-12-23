import Equiv.Whole.RelF4LockPinExamples
import Equiv.Whole.AllocF4Examples
import Equiv.Whole.AllocF4Reach
import Equiv.Whole.RelF4WalkLibPinExamples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6 for the pinned malloc leaf at a reached entry

`HeadF1 ∧ MidBlockF4At ∧ CurL ∧ LibCallOkAt` hold together at a **reached** `malloc` cursor, with
the mutation at the same cursor. F4 has no `malloc` program in `data/p3d-programs`, so the program is
`docs/hypotheses/f4-examples/mallocsmall.ll` (`%p = call ptr @malloc(i64 4)`, `store`, `load`,
`ret`), a `.ll` with its recorded `.v.ast` and `.vellvm-i.json`; it counts as corpus for rule 6.

* Correspondence facts for `mallocsmall.ll`: `lower_small : lower smallP = smallV`,
  `corrP_small`, `corrWith_small` (at `smallW := inferWits`), `sc_small`.
* `small_pin`: `RelF4LockPinExamples.pinMid_entry0_real` at `mallocsmall.ll`, at every oracle: the
  real entry pair meets `HeadF1`, `SegAt`, the globals invariants, `LibTable`, `MidBlockF4At` and
  `CurL` at block `0`, `isp = []`, `isr = b.insts`, `ρ = #[]`, `s = enterSt … s1`.
* **Instance** `small_walk` (`Orc.zero`, which is `LibOk'`): `LibCallOkAt` holds at that cursor
  (`CurOk` from `libOk'_zero`), and `RelF4WalkLibPin.walk_step4_lib_pin` (the `malloc` arm, whose
  answer comes from `MallocOkPin.mallocOk_pin`) gives `WalkOut4At … c` for the code after the call.
* **Mutation** `small_mut` (`oM`: the `int` answer at tick 3, `malloc`'s `allocSucceeds` read, is the
  failing `1`; `oM` differs from `Orc.zero` only there): the same pinned cursor is reached,
  `MidBlockF4At ∧ CurL` hold there, and `LibCallOkAt` is false
  (`RelF4WalkLibPinExamples.not_libCallOkAt_oM`, after identifying the entry state with the machine's
  by a kernel run, `small_enter_oM`). So the leaf's `LibCallOkAt` premise is not vacuous at a reached
  cursor.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.RelF4WalkLibPinReached

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory
attribute [local simp] ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array
set_option linter.unusedSimpArgs false
@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.AllocF4Examples
open Equiv.Bridge (PtrMap MemMap)
open ITree Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 100000
set_option autoImplicit false
/-- Vellvm's lowered `mallocsmall.ll` (the recorded `.v.ast`, lowered). -/
def smallV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/mallocsmall.v.ast"
/-- Vellvm's `lower` of the parsed program is the recorded one. -/
theorem lower_small : lower smallP = smallV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs smallP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs smallP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs smallP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, smallP, smallV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_small : CorrP smallP smallM :=
  ⟨lower_small ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩
def smallW : List FnWit :=
  match inferWits smallV smallM with
  | .ok ws => ws
  | .error _ => []
theorem corrWith_small : CorrWith smallW (lower smallP) smallM := by
  rw [lower_small]
  exact corrWith?_sound (by
    have h : (corrWith? smallW smallV smallM).toBool = true := by decide +kernel
    revert h; cases corrWith? smallW smallV smallM <;> simp [Except.toBool])
theorem sc_small : Equiv.Corr.scalarParamsD smallP = true := by decide +kernel

open Equiv.Whole.RelF4WalkLibPinExamples (fn0 hfn start_sM libOk'_zero oM not_libCallOkAt_oM s1 b0)
open Equiv.Whole.LibOkExactF4Stmt (MidBlockF4At CurL LibCallOkAt)
open Equiv.Whole.LibOkExactLockGlue (WalkOut4At)
theorem small_hd : smallB0.blk_code = smallB0.blk_code.head! :: smallB0.blk_code.tail := by
  with_unfolding_all rfl
theorem small_nc : Equiv.Whole.RelF4.isUCall smallB0.blk_code.head! = false := by decide +kernel
theorem small_li : Equiv.Whole.GlueF4.libIntr? smallB0.blk_code.head! = some (string.ofString "malloc") := by decide +kernel
theorem small_mi : Equiv.Whole.mainIdx smallM = some 0 := by decide +kernel

open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RelF4 (InvF4)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.LibOkExactLockGlue (CurOk curOk_of_libOk')
set_option maxHeartbeats 1000000

theorem small_hdf : (lower smallP).m_definitions[0]? = some smallDf := by rw [small_defs]; rfl
theorem small_ty : fn0.ty = ⟨[], .int 32, false⟩ := by decide +kernel

/-- The pinned entry witness (`pinMid_entry0_real`) at `mallocsmall.ll`, at every oracle. -/
theorem small_pin (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      (haveI : Who := Who.main; (initModule smallM : M Unit).run o { mem := Mem.empty } =
        .ret [] (.ok (), s1)) ∧
      fn0.blocks[0]? = some b ∧
      HeadF1 smallV smallW smallM F s0.2.2 w d (entryMainV smallDf smallB0 s0 σ2 va)
        (GlueF4.entryL4 smallM o 0 fn0 [] s1 n) ∧
      Equiv.Whole.RunHypF3.SegAt F (entryMainV smallDf smallB0 s0 σ2 va) (mainPos0 smallDf smallB0 s0 σ2 va) ∧
      GlueF4.GlobalsInv μ0 smallV s0.2.2 (GlueF4.entryL4 smallM o 0 fn0 [] s1 n).s0 ∧
      GlueF4.GlobalsLogInv μ0 smallV s0.2.2 (GlueF4.entryL4 smallM o 0 fn0 [] s1 n).s0.mem ∧
      GlueF4.LibTable smallV F s0.2.2 ∧
      MidBlockF4At smallV μ0 F smallM o s0.2.2 w d (Equiv.Corr.deadF4 smallV d)
        (entryMainV smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM o 0 fn0 [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM o 0 fn0 [] s1 n))
        (some (mainPos0 smallDf smallB0 s0 σ2 va)) 0 b [] b.insts ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) ∧
      CurL smallM 0 (pure []) o (GlueF4.entryL4 smallM o 0 fn0 [] s1 n) 0 b ([] : List Val).toArray b.insts
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) := by
  have h := Equiv.Whole.RelF4LockPinExamples.pinMid_entry0_real smallP smallM inF4_small
    sc_small corrP_small smallW corrWith_small smallDf 0 fn0 small_hdf
    (by rw [small_defs]; exact List.mem_singleton_self _) (by decide +kernel)
    (by rw [Equiv.Sim.VMainF1.main_str]; rfl) (by decide +kernel) small_mi hfn (by decide +kernel)
    smallB0 small_find (List.eq_nil_of_length_eq_zero small_args) small_ty o
  rw [lower_small] at h
  exact h

open Equiv.Whole.LibOkExactReachExamples (okv) in
/-- The entry state at `oM` is the `CurL` state of `RelF4WalkLibPinExamples` (kernel run). -/
theorem small_enter_oM (s1 : St)
    (hi : (haveI : Who := Who.main; (initModule smallM : M Unit).run oM { mem := Mem.empty }) = .ret [] (.ok (), s1)) :
    (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) = Equiv.Whole.RelF4WalkLibPinExamples.s1 := by
  have hk : (okv (haveI : Who := Who.main; (initModule smallM : M Unit).run oM { mem := Mem.empty })).map
      (fun r => haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) r.2.2) =
      some Equiv.Whole.RelF4WalkLibPinExamples.s1 := by decide +kernel
  rw [hi] at hk
  exact Option.some.inj hk

theorem small_b (b : Block) (h : fn0.blocks[0]? = some b) : b = b0 := by
  have h' : fn0.blocks[0]? = some b0 := by
    show fn0.blocks[0]? = some fn0.blocks[0]!
    have hs : 0 < fn0.blocks.size := by decide +kernel
    rw [getElem!_pos fn0.blocks 0 hs, getElem?_pos fn0.blocks 0 hs]
  rw [h'] at h; exact (Option.some.inj h).symm

/-- **Instance (rule 6).** At `mallocsmall.ll`'s real entry and `Orc.zero`: `HeadF1 ∧ MidBlockF4At ∧
CurL ∧ LibCallOkAt` at the `malloc` call, and the pinned lib leaf `walk_step4_lib_pin` gives
`WalkOut4At` to the code after it. -/
theorem small_walk :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      HeadF1 smallV smallW smallM F s0.2.2 w d (entryMainV smallDf smallB0 s0 σ2 va)
        (GlueF4.entryL4 smallM Orc.zero 0 fn0 [] s1 n) ∧
      MidBlockF4At smallV μ0 F smallM Orc.zero s0.2.2 w d (Equiv.Corr.deadF4 smallV d)
        (entryMainV smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM Orc.zero 0 fn0 [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM Orc.zero 0 fn0 [] s1 n))
        (some (mainPos0 smallDf smallB0 s0 σ2 va)) 0 b [] b.insts ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) ∧
      CurL smallM 0 (pure []) Orc.zero (GlueF4.entryL4 smallM Orc.zero 0 fn0 [] s1 n) 0 b ([] : List Val).toArray b.insts
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) ∧
      LibCallOkAt smallM Orc.zero fn0 ([] : List Val).toArray b.insts
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) ∧
      WalkOut4At smallV smallM F s0.2.2 Orc.zero 0 (pure []) μ0 (mainPos0 smallDf smallB0 s0 σ2 va) w d
        (entryMainV smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM Orc.zero 0 fn0 [] s1 n) 0 b
        smallB0.blk_code.tail := by
  obtain ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hi, -, hH, hS, hG, hGLog, hLib, hM, hCur⟩ := small_pin Orc.zero
  have hD : Equiv.Corr.InF4D smallV := lower_small ▸ Equiv.Corr.lower_F4 smallP inF4_small
  have hL : Equiv.Corr.InF4L smallM :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 smallP inF4_small) inF4_small sc_small corrP_small
  have hOk : CurOk smallM 0 (pure []) Orc.zero := curOk_of_libOk' libOk'_zero start_sM
  have hLC := hOk _ _ _ _ _ _ hfn hCur
  refine ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hH, hM, hCur, hLC, ?_⟩
  -- the entry state's OS is unstarted: `initModule` keeps it (`keepsOs_initModule`) and `enterSt`
  -- leaves it as is
  have hos1 : (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1).os.started = false :=
    Equiv.Whole.RelF4.os_of_run (s := { mem := Mem.empty }) (s' := s1)
      (LLVM2Lean.IR.keepsOs_initModule _) hi rfl
  exact Equiv.Whole.RelF4WalkLibPin.walk_step4_lib_pin smallV smallW smallM F s0.2.2 Orc.zero
    (lower_small ▸ corrWith_small) (fr := false) hD (Equiv.Corr.inF4aL_of_inF4L hL) hH hS hG hGLog hLib
    Equiv.Whole.RelF4WalkLibPin.instsRunCall_holds hfn hM hCur hos1 hLC smallB0.blk_code.head!
    smallB0.blk_code.tail (by simp only [mainPos0, Equiv.Whole.RunHypF3.entryFrm]; exact small_hd)
    small_nc _ small_li

/-- **Mutation (rule 6).** At `oM` (the `allocSucceeds` answer is `1`) the same entry cursor is
reached with `MidBlockF4At ∧ CurL`, but `LibCallOkAt` fails there. -/
theorem small_mut :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      MidBlockF4At smallV μ0 F smallM oM s0.2.2 w d (Equiv.Corr.deadF4 smallV d)
        (entryMainV smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM oM 0 fn0 [] s1 n)
        (InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 smallDf smallB0 s0 σ2 va) (GlueF4.entryL4 smallM oM 0 fn0 [] s1 n))
        (some (mainPos0 smallDf smallB0 s0 σ2 va)) 0 b [] b.insts ([] : List Val).toArray
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) ∧
      CurL smallM 0 (pure []) oM (GlueF4.entryL4 smallM oM 0 fn0 [] s1 n) 0 b ([] : List Val).toArray b.insts
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) ∧
      ¬ LibCallOkAt smallM oM fn0 ([] : List Val).toArray b.insts
        (haveI : Who := Who.main; enterSt {} 0 (fn0.attrs.meet {}) s1) := by
  obtain ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hi, hb, -, -, -, -, -, hM, hCur⟩ := small_pin oM
  refine ⟨F, s0, σ2, va, s1, μ0, n, d, w, b, hM, hCur, ?_⟩
  rw [small_b b hb, small_enter_oM s1 hi]
  exact not_libCallOkAt_oM

end Equiv.Whole.RelF4WalkLibPinReached
