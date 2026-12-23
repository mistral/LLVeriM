import Equiv.Whole.FnF4PtrLocal
import Equiv.Whole.FnF4PtrExamples

/-!
# Rule 6 for the per-call F4 statements with pointer arguments into caller blocks

**Status: statement stage**. The facts below are kernel-checked and
`sorry`-free; they fix the rule-6 program and show the premises the statements need hold on it.

The program is `data/fn-call/fn_call_ptr_local.ll` (recorded with Vellvm's `vellvm -i`):
`@wr9(ptr %p)` stores 9 through `%p`, loads it back and returns it; `@wr7` does the same with 7;
`@main` allocates `%p` (an `alloca`, so a **caller stack block**), stores 5 there, calls `@wr9(%p)`,
then loads `%p` and returns the call's result plus the loaded value. The call `@wr9(%p)` is a call
site of `PtrCallSite`'s kind: its argument points into the caller's `alloca` block, which no entry
map relates (`FnF4Ptr`'s `ArgsRelEntry` cannot hold for it).

* **Setting** (kernel): `inF4_local` (F4), `scalarParams_local` (pointer parameters admitted),
  `corrP_local`, `fnIdx_local_*`, `ptrCall_local_wr9`/`_wr7` (`PtrCall`, return `i32`, one `ptr`
  parameter).
* **Instance (whole program, LLVM2Lean)**: `run_local_main_zero`: `@main` returns `18 = 9 + 9`: the
  callee's return value is 9 and the caller reads back 9 from its `alloca` block after the call, i.e.
  the write through the pointer argument is visible to the caller (the content of
  `equiv_F4_call_ptr_local_mem_stmt`). Vellvm's `@main` returns 18 too (`fn_call_ptr_local.ll.v.ast`,
  recorded from Vellvm's own run).
* **Mutation (N4: both sides defined, disagreeing)**: `fn_call_ptr_local_mut.ll`, the same program
  whose `@main` calls `@wr7(%p)` (`localMutM`). LLVM2Lean's `@main` is defined and returns `14 = 7 + 7`
  (`run_localMut_main_zero`, kernel): the callee returns 7 and the caller's block holds 7. Against
  Vellvm's `@wr9` call (9, block holds 9) both conclusions fail at the call: the returned values
  `9`/`7` are not `ValRel`-related at any map (`not_valRel_9_7`), so neither `CallRet μ i32` nor the
  `_mem` conclusion's `ValRel μ'.ι` can hold (`not_callRet_9_7`). The mutation changes the
  LLVM2Lean program, so the mutated pair is not a `CorrWith` pair: the check is at the conclusion
  level (`not_callRet_9_7` at any map), not a premise-keeping mutation of the theorem.

**The closed `PtrCallSite` instance** at `@main`'s `@wr9(%p)` call (a `Reach4` position one
instruction after the `store`, with `R_F4X` there) is in `FnF4PtrLocalSiteExamples`
(`ptrCallSite_local_wr9`): `Lk` at `@main`'s entry, then the lock's instruction legs through the
`alloca` and the `store`, then `FnF4PtrLocalSite.ptrCallSite_of_R` at the call.
-/

namespace Equiv.Whole.FnF4PtrLocalExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Whole.FnF4Examples (i32)
open Equiv.Bridge (PtrMap ValRel MemMap)

set_option autoImplicit false

/-- `fn_call_ptr_local.ll` (Vellvm). -/
def localP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_ptr_local.ll.v.ast"
/-- `fn_call_ptr_local.ll` (LLVM2Lean). -/
def localM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_ptr_local.ll"
/-- The mutation `fn_call_ptr_local_mut.ll` (LLVM2Lean): `@main` calls `@wr7`. -/
def localMutM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_ptr_local_mut.ll"

/-! ## The setting -/

section lowerLocal
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)

/-- `fn_call_ptr_local.ll`, lowered (Vellvm). -/
def localV : VProg := vellvm_prog% "data/fn-call/fn_call_ptr_local.ll.v.ast"
set_option maxRecDepth 10000 in
theorem lower_local : lower localP = localV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "wr9")) (callee_attrs localP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs localP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, localP, localV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil,
    fnCall_tI, fnCall_tP, fnCall_tF]
end lowerLocal

theorem corrP_local : Equiv.Corr.CorrP localP localM := by
  exact ⟨lower_local ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
      Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

theorem inF4_local : Equiv.Fragment.InF4 localP := by decide +kernel
theorem scalarParams_local : Equiv.Corr.scalarParamsD localP = true := by decide +kernel
theorem fnIdx_local_wr9 : fnIdx localM "wr9" = some 0 := by decide +kernel
theorem fnIdx_local_wr7 : fnIdx localM "wr7" = some 1 := by decide +kernel
theorem fnIdx_local_main : fnIdx localM "main" = some 2 := by decide +kernel

theorem ptrCall_local_wr9 : ∃ fn, localM.funcs[0]? = some fn ∧ PtrCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ fn.ty.params = [.ptr 0] := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, localM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.ptr 0], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold PtrCall; rw [hty]
  exact ⟨⟨by simp, .inl ⟨32, rfl⟩, rfl⟩, .int 32, rfl⟩

theorem ptrCall_local_wr7 : ∃ fn, localM.funcs[1]? = some fn ∧ PtrCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ fn.ty.params = [.ptr 0] := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, localM.funcs[1]? = some fn ∧
      fn.ty = ⟨[.ptr 0], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold PtrCall; rw [hty]
  exact ⟨⟨by simp, .inl ⟨32, rfl⟩, rfl⟩, .int 32, rfl⟩

/-! ## The runs (kernel) -/

/-- Instance: LLVM2Lean's `@main` returns `18`: `@wr9` returns 9 and the caller's `alloca` block
holds 9 after the call. -/
theorem run_local_main_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} localM 2 [] FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 18#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- Mutation: LLVM2Lean's `@main` calling `@wr7` is defined and returns `14`. -/
theorem run_localMut_main_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} localMutM 2 [] FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 14#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- The mutation's returned values are not related at any map. -/
theorem not_valRel_9_7 (ι : PtrMap) :
    ¬ ValRel ι i32 (FnF4PtrExamples.vI 9) (.int 32 (.val 7#32)) := by
  intro hV
  generalize hw : (7#32 : BitVec 32) = w at hV
  cases hV
  have := congrArg BitVec.toNat hw
  revert this; decide +kernel

/-- So the call-time conclusion's return relation fails on the mutation, whatever the map. -/
theorem not_callRet_9_7 (μ : MemMap) :
    ¬ CallRet μ i32 (FnF4PtrExamples.vI 9) (.int 32 (.val 7#32)) := by
  rintro ⟨μ', -, hV⟩
  exact not_valRel_9_7 μ'.ι hV

end Equiv.Whole.FnF4PtrLocalExamples
