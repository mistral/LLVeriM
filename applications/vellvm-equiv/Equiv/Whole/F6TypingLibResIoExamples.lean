import Equiv.Whole.F6TypingLibResIo
import Equiv.Examples.P3dF4

/-!
# Rule 6: `io_ret_i32` on two programs

`libRes_io` (`LibIoResLeaf`) gets its `fitsD dt v` conjunct in two steps. The `puts`/`putchar`
result is an `i8` (`LibResIo.retO_i8_puts`/`_putchar`). The call's type `dt` is the declared `i32`
(`LibResIo.io_ret_i32`, from `InF6 p`). Because `fitsD` does not compare integer widths, an `i8` fits
`i32`, but it does not fit `ptr`.

* **Instance**: `data/p3d-programs/F4/puts.ll` (in F4). Its `%r = call i32 @puts(ptr @msg)` is a
  head with `libIntr? = none` (`libIntr_none_puts`), so `LibIoResLeaf` covers it. It is a site of
  `io_ret_i32` (`putsSite_puts`), and an `i8` result fits there (`fits_puts`).
* **Mutation**: `data/f6-cov/puts_at_ptr.ll` (not valid LLVM) calls the same declared `@puts` at
  `ptr`. The site exists (`putsSite_putsAtPtr`) and an `i8` does not fit `ptr` (`not_fits_putsAtPtr`).
  So `io_ret_i32` without its fragment premise is false (`not_ioRetI32_noFrag`), and so is
  `LibIoResLeaf`'s `fitsD` conjunct at that head. The program is not in F4, F5 or F6 (`callX`'s
  `sigX` reads the call's type against `@puts`'s prototype), so the premise `InF4 p ∨ InF5 p` does
  real work.
-/

namespace Equiv.Whole.F6TypingLibResIoExamples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
  Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Whole.F6Typing
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-- A call of `@puts` at type `dt`, as a `Bool` (`instr` has no `DecidableEq`). -/
def putsAt (dt : dtyp) : instr dtyp → Bool
  | INSTR_Call (dt', EXP_Ident (ID_Global g)) _ _ _ =>
    dtEq dt' dt && decide (g = Equiv.FragX.nm "puts")
  | _ => false

/-- The statement of `io_ret_i32` at `@puts`, without its premise `InF6 p`. -/
def IoRetI32At (q : VProg) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ b ∈ blks (df_instrs d), ∀ (id : instr_id) md (dt : dtyp) args anns obs,
    ((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) ∈
      b.blk_code → q.m_declarations.any (fun d => decide (dc_name d = Equiv.FragX.nm "puts")) = true →
      dt = DTYPE_Base (DTYPE_I 32)

/-- `puts` returns an `i8` (`retO_i8_puts`); it fits `i32`, as `fitsD` does not compare widths. -/
theorem fits_i8_i32 (n) : fitsD (DTYPE_Base (DTYPE_I 32))
    (Vellvm.Semantics.DynamicValues.DVALUE_Base (Vellvm.Semantics.DynamicValues.DVALUE_I 8 n)) =
      true := rfl

/-! ## Instance: `puts.ll` -/

open Equiv.Examples.P3dF4 (F4_putsP F4_putsV inF4_F4_puts lower_F4_puts)

theorem inF6_puts : Equiv.Fragment.InF6 F4_putsP := inF4_F4_puts.inF5.inF6

set_option maxRecDepth 100000 in
/-- `puts.ll` has a `puts` site at `i32` in a block of a definition, and declares `@puts`. -/
theorem putsSite_puts : ((lower F4_putsP).m_definitions.any fun d =>
    (blks (df_instrs d)).any fun b => b.blk_code.any fun e =>
      putsAt (DTYPE_Base (DTYPE_I 32)) e.1.2) = true ∧
    (lower F4_putsP).m_declarations.any
      (fun d => decide (dc_name d = Equiv.FragX.nm "puts")) = true := by
  rw [lower_F4_puts]; exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- At every head of `puts.ll`'s definitions, a call of `@puts` is not an intrinsic: `LibIoResLeaf`'s
`libIntr? = none` premise holds there, so its step is `LibCallStep.io`. -/
theorem libIntr_none_puts : ((lower F4_putsP).m_definitions.all fun d =>
    (blks (df_instrs d)).all fun b => b.blk_code.all fun e =>
      !putsAt (DTYPE_Base (DTYPE_I 32)) e.1.2 || (GlueF4.libIntr? e).isNone) = true := by
  rw [lower_F4_puts]; decide +kernel

/-- **Instance**: `io_ret_i32` holds on `puts.ll`, and the `i8` result of `puts` fits its site's
type. -/
theorem fits_puts (n) : IoRetI32At (lower F4_putsP) ∧
    fitsD (DTYPE_Base (DTYPE_I 32))
      (Vellvm.Semantics.DynamicValues.DVALUE_Base (Vellvm.Semantics.DynamicValues.DVALUE_I 8 n)) =
      true :=
  ⟨fun _ hd _ hb _ _ _ _ _ _ hi hdecl =>
    LibResIo.io_ret_i32 inF6_puts hd hb hi (by decide +kernel) hdecl, fits_i8_i32 n⟩

/-! ## Mutation: `puts_at_ptr.ll` -/

def putsAtPtrP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/puts_at_ptr.ll.v.ast"
def putsAtPtrV : VProg := vellvm_prog% "data/f6-cov/puts_at_ptr.ll.v.ast"

theorem not_inF4_putsAtPtr : ¬ Equiv.Fragment.InF4 putsAtPtrP := by decide +kernel
theorem not_inF5_putsAtPtr : ¬ Equiv.Fragment.InF5 putsAtPtrP := by decide +kernel
theorem not_inF6_putsAtPtr : ¬ Equiv.Fragment.InF6 putsAtPtrP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_putsAtPtr : lower putsAtPtrP = putsAtPtrV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs putsAtPtrP) =
      some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs putsAtPtrP) =
      some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs putsAtPtrP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, putsAtPtrP, putsAtPtrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- `puts_at_ptr.ll` has a `puts` site at `ptr`, and declares `@puts`. -/
theorem putsSite_putsAtPtr : ((lower putsAtPtrP).m_definitions.any fun d =>
    (blks (df_instrs d)).any fun b => b.blk_code.any fun e =>
      putsAt (DTYPE_Base DTYPE_Pointer) e.1.2) = true ∧
    (lower putsAtPtrP).m_declarations.any
      (fun d => decide (dc_name d = Equiv.FragX.nm "puts")) = true := by
  rw [lower_putsAtPtr]; exact ⟨by decide +kernel, by decide +kernel⟩

/-- An `i8` does not fit `ptr`: at `puts_at_ptr.ll`'s head, `LibIoResLeaf`'s `fitsD dt v` fails for
`puts`' result. -/
theorem not_fits_putsAtPtr (n) : fitsD (DTYPE_Base DTYPE_Pointer)
    (Vellvm.Semantics.DynamicValues.DVALUE_Base (Vellvm.Semantics.DynamicValues.DVALUE_I 8 n)) =
      false := rfl

/-- **Mutation**: without `InF6 p`, `io_ret_i32` is false: `puts_at_ptr.ll` calls the declared
`@puts` at `ptr`. -/
theorem not_ioRetI32_noFrag : ¬ IoRetI32At (lower putsAtPtrP) := by
  intro h
  obtain ⟨hs, hdecl⟩ := putsSite_putsAtPtr
  simp only [List.any_eq_true] at hs
  obtain ⟨d, hd, b, hb, ⟨⟨id, i⟩, md⟩, he, hm⟩ := hs
  simp only at hm
  unfold putsAt at hm
  split at hm
  · rename_i dt' g args anns obs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨ht, rfl⟩ := hm
    have := h d hd b hb id md dt' args anns obs he hdecl
    rw [dtEq_eq ht] at this; cases this
  · cases hm

end Equiv.Whole.F6TypingLibResIoExamples
