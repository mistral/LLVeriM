import Equiv.Whole.F2frExamples

/-!
# F4: a pointer in an integer initialiser is outside `CorrP`

F4's memory types exclude `ptr` (`FragmentX.memTyOk`: `TYPE_Pointer` only from `k = 6`), so no
`store`, `load` or global of F4 holds a pointer. The residual case is an integer-typed initialiser
that names a global, e.g. `@g = global [1 x i64] [i64 @h]` (`globalptrpun.ll` in
`docs/hypotheses/f4-examples/`): `atomX 4` accepts `@h` at any element type (`atomXL` checks
`tyOk` of `i64`, not that the atom's type is the element's), so the program **is in F4 and F4fr**
(`inF4_pun`, `inF4fr_pun`). If it had a counterpart, a later `load i64` of `@g` would read pointer
bytes as an integer (D-0020's leak: Vellvm's run returns `i32 32`, the low bits of `@h`'s concrete
address, `globalptrpun.vellvm-i.json`).

It has none: **no LLVM2Lean module corresponds to it** (`not_corr_pun`, `not_corrP_pun`, for every
`m`). `Corr.ConstRel` relates a global name only at `ptr` (`ConstRel.global`/`func`/`decl`), so an
`i64` element `@h` has no related constant; LLVM2Lean's elaborator rejects the file too
(`ll_file%`: "global @g: @h is not a constant of type i64"). So `CorrP` closes the case, and F4
needs no decider clause, run hypothesis or excuse for it. At F6 (pointers in memory) the D-0020
leak must be decided.
-/

namespace Equiv.Whole.PtrInitF4Examples

open Equiv Equiv.Corr Equiv.Whole
open Vellvm.Numeric
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

def pP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/globalptrpun.v.ast"
def pV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/globalptrpun.v.ast"

/-- `globalptrpun.ll` is in F4. -/
theorem inF4_pun : Equiv.Fragment.InF4 pP := by decide +kernel
/-- `globalptrpun.ll` is in F4fr. -/
theorem inF4fr_pun : Equiv.Fragment.InF4fr pP := by decide +kernel

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Arr (env) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Ptr (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option maxRecDepth 10000 in
theorem lower_pun : lower pP = pV := by
  simp [lower, pP, pV, link_all, resolve_module_refs, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    ft_metadata, ft_exp.ftexp]

/-- A global name is not a constant of an integer type. -/
theorem not_constRel_identInt (m : LLVM2Lean.IR.Module) (sz : positive) (x : raw_id) (c) :
    ¬ ConstRel m (.DTYPE_Base (.DTYPE_I sz)) (.EXP_Ident (.ID_Global x)) c := by
  intro h; cases h

/-- Nor is an integer array literal whose element is a global name. -/
theorem not_constRel_arr1 (m : LLVM2Lean.IR.Module) (n : N) (sz : positive) (x : raw_id) (c) :
    ¬ ConstRel m (.DTYPE_Array false n (.DTYPE_Base (.DTYPE_I sz)))
      (.EXP_Array [(.DTYPE_Base (.DTYPE_I sz), .EXP_Ident (.ID_Global x))]) c := by
  intro h
  cases h with
  | array _ _ _ _ hs => cases hs with
    | cons h1 _ => exact not_constRel_identInt m sz x _ h1

/-- **No module corresponds to `globalptrpun.ll`**: the initialiser of `@g` has no related
constant. -/
theorem not_corr_pun (m : LLVM2Lean.IR.Module) : ¬ Corr pV m := by
  rintro ⟨ws, h⟩
  have hg := h.globals
  generalize m.globals.toList = gls at hg
  simp only [pV] at hg
  cases hg with | cons _ hr => cases hr with | cons h2 _ =>
  obtain ⟨-, -, -, -, -, ⟨e0, c, he0, -, hc⟩, -⟩ := h2
  cases he0
  exact not_constRel_arr1 m 1 64 _ c hc

/-- The same for `CorrP`, so `globalptrpun.ll` is outside `equiv_F4`'s hypotheses. -/
theorem not_corrP_pun (m : LLVM2Lean.IR.Module) : ¬ CorrP pP m :=
  fun h => not_corr_pun m (lower_pun ▸ h.1)

end Equiv.Whole.PtrInitF4Examples
