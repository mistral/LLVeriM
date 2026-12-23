import Equiv.Whole.F6TypingLibRes
import Equiv.Whole.F6CoverageCexRun
import Equiv.Whole.F6TypingCorr

/-!
# Rule 6: `malloc_call_ptr` on two programs

`libRes_intr`'s `malloc` case rests on `FactsF6.malloc_call_ptr` (a call of the declared `@malloc` in
an F6 program is at `ptr`), which makes the malloc'd pointer fit the call's type.

* **Instance**: `data/f6-cov/uaf_aligned.ll` (in F4 and F5). Its `%p = call ptr @malloc(i64 4)` is a
  site of `malloc_call_ptr` (`mallocSite_uafAligned`), and a pointer result fits there
  (`fits_uafAligned`).
* **Mutation**: `data/f6-cov/malloc_at_i32.ll` (not valid LLVM) calls the same `@malloc` at `i32`.
  The site exists (`mallocSite_mallocAtI32`) and a pointer does not fit `i32`
  (`not_fits_mallocAtI32`), so `malloc_call_ptr` without its fragment premise is false
  (`not_mallocCallPtr_noFrag`). The program is not in F4, F5 or F6 (`callX`'s `sigX` reads the
  call's type against `@malloc`'s prototype), so the premise `InF6 p` does real work.
-/

namespace Equiv.Whole.F6TypingLibResExamples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
  Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Whole.F6Typing
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-- A call of `@malloc` at type `dt`, as a `Bool` (`instr` has no `DecidableEq`). -/
def mallocAt (dt : dtyp) : instr dtyp → Bool
  | INSTR_Call (dt', EXP_Ident (ID_Global g)) _ _ _ =>
    dtEq dt' dt && decide (g = Equiv.FragX.nm "malloc")
  | _ => false

/-- The statement of `malloc_call_ptr` without its premise `InF6 p`. -/
def MallocCallPtrAt (q : VProg) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ b ∈ blks (df_instrs d), ∀ (id : instr_id) md (dt : dtyp) args anns obs,
    ((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "malloc"))) args anns obs), md) ∈
      b.blk_code → dt = DTYPE_Base DTYPE_Pointer

/-! ## Instance: `uaf_aligned.ll` -/

open Equiv.Whole.F6CoverageCex (uafAlignedP inF4_uafAligned)
open Equiv.Whole.F6CoverageCexRun (uafAlignedV lower_uafAligned)

theorem inF6_uafAligned : Equiv.Fragment.InF6 uafAlignedP := inF4_uafAligned.inF5.inF6

set_option maxRecDepth 100000 in
/-- `uaf_aligned.ll` has a `malloc` site at `ptr` in a block of a definition. -/
theorem mallocSite_uafAligned : ((lower uafAlignedP).m_definitions.any fun d =>
    (blks (df_instrs d)).any fun b => b.blk_code.any fun e =>
      mallocAt (DTYPE_Base DTYPE_Pointer) e.1.2) = true := by
  rw [lower_uafAligned]; decide +kernel

/-- **Instance**: `malloc_call_ptr` holds on `uaf_aligned.ll`, and the malloc'd pointer fits its
site's type. -/
theorem fits_uafAligned (a) : MallocCallPtrAt (lower uafAlignedP) ∧
    fitsD (DTYPE_Base DTYPE_Pointer) (Vellvm.Semantics.DynamicValues.DVALUE_Base
      (Vellvm.Semantics.DynamicValues.DVALUE_Pointer a)) = true :=
  ⟨fun _ hd _ hb _ _ _ _ _ _ hi => Equiv.Corr.FactsF6.malloc_call_ptr inF6_uafAligned hd hb hi, rfl⟩

/-! ## Mutation: `malloc_at_i32.ll` -/

def mallocAtI32P : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/malloc_at_i32.ll.v.ast"
def mallocAtI32V : VProg := vellvm_prog% "data/f6-cov/malloc_at_i32.ll.v.ast"

theorem not_inF4_mallocAtI32 : ¬ Equiv.Fragment.InF4 mallocAtI32P := by decide +kernel
theorem not_inF5_mallocAtI32 : ¬ Equiv.Fragment.InF5 mallocAtI32P := by decide +kernel
theorem not_inF6_mallocAtI32 : ¬ Equiv.Fragment.InF6 mallocAtI32P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_mallocAtI32 : lower mallocAtI32P = mallocAtI32V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs mallocAtI32P) =
      some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs mallocAtI32P) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs mallocAtI32P = C at h0 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h2
  simp [h0, h2, mallocAtI32P, mallocAtI32V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 100000 in
/-- `malloc_at_i32.ll` has a `malloc` site at `i32`. -/
theorem mallocSite_mallocAtI32 : ((lower mallocAtI32P).m_definitions.any fun d =>
    (blks (df_instrs d)).any fun b => b.blk_code.any fun e =>
      mallocAt (DTYPE_Base (DTYPE_I 32)) e.1.2) = true := by
  rw [lower_mallocAtI32]; decide +kernel

/-- A pointer does not fit `i32`. -/
theorem not_fits_mallocAtI32 (a) : fitsD (DTYPE_Base (DTYPE_I 32))
    (Vellvm.Semantics.DynamicValues.DVALUE_Base (Vellvm.Semantics.DynamicValues.DVALUE_Pointer a)) =
      false := rfl

/-- **Mutation**: without `InF6 p`, `malloc_call_ptr` is false: `malloc_at_i32.ll` calls `@malloc`
at `i32`. -/
theorem not_mallocCallPtr_noFrag : ¬ MallocCallPtrAt (lower mallocAtI32P) := by
  intro h
  have hs := mallocSite_mallocAtI32
  simp only [List.any_eq_true] at hs
  obtain ⟨d, hd, b, hb, ⟨⟨id, i⟩, md⟩, he, hm⟩ := hs
  simp only at hm
  unfold mallocAt at hm
  split at hm
  · rename_i dt' g args anns obs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨ht, rfl⟩ := hm
    have := h d hd b hb id md dt' args anns obs he
    rw [dtEq_eq ht] at this; cases this
  · cases hm

end Equiv.Whole.F6TypingLibResExamples
