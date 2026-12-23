import Equiv.Whole.RelF2fr
import Equiv.Whole.F2Examples

/-!
# `equiv_F2fr` on a `freeze` of a vector

`docs/hypotheses/f2fr-examples/frzvec.ll`: `@main` freezes `<2 x i32> <i32 3, i32 poison>`,
extracts both lanes, masks the frozen lane with `and 7` and returns `3` plus it (Vellvm: 3, `i32 0` for the frozen lane). `frzvec.v.ast` is the
matching Vellvm dump in the printer's format (`vellvm -print-ast`).

* `inF2fr_fv`, `not_inF2_fv`, `not_inF1fr_fv`: the program is in F2fr only (`decide +kernel`):
  `freeze` is what F2fr adds to F2, and the vector is what F2 adds to F1.
* `corrP_fv`, `fileOk_fv`: `equiv_F2fr`'s other premises, decided.
* `E2_callAgg`: `equiv_F2fr` on `call_agg.ll` (by-value `{i32, i32}` parameter and return).
* **Instance** `E2_fv`: `equiv_F2fr` applied to it. Its axioms are `equiv_F2fr`'s: propext,
  Classical.choice and Quot.sound.
* **Mutation** `not_corrP_fvMut`: LLVM2Lean's module with the frozen lane changed
  (`<i32 3, i32 4>`) is not `CorrP`-related to the program, so the instance's `CorrP` premise is
  not vacuous on the `freeze` of an aggregate operand.
-/

namespace Equiv.Whole.F2frExamples

open Equiv Equiv.Corr Equiv.Whole
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

set_option autoImplicit false

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_VectorI (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]; rfl
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def fvP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f2fr-examples/frzvec.v.ast"
def fvV : VProg := vellvm_prog% "docs/hypotheses/f2fr-examples/frzvec.v.ast"
def fvM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f2fr-examples/frzvec.ll"

theorem inF2fr_fv : Equiv.Fragment.InF2fr fvP := by decide +kernel
theorem not_inF2_fv : ¬ Equiv.Fragment.InF2 fvP := by decide +kernel
theorem not_inF1fr_fv : ¬ Equiv.Fragment.InF1fr fvP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_fv : lower fvP = fvV := by
  simp [lower, fvP, fvV, link_all, resolve_module_refs, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    ft_metadata, ft_exp.ftexp]

theorem corrP_fv : CorrP fvP fvM :=
  ⟨lower_fv ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_fv : FileOk "frzvec.ll" := by unfold FileOk; decide +kernel

/-- **`equiv_F2fr` on `frzvec.ll`.** -/
theorem E2_fv (ι : Equiv.Bridge.PtrMap) : E2 ι fvP fvM "frzvec.ll" :=
  RelF2fr.equiv_F2fr ι fvP fvM "frzvec.ll" inF2fr_fv corrP_fv fileOk_fv

/-- `frzvec.ll` with the poison lane replaced by `i32 4`. -/
def fvMut : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
  %v = freeze <2 x i32> <i32 3, i32 4>
  %a = extractelement <2 x i32> %v, i32 0
  %b = extractelement <2 x i32> %v, i32 1
  %c = and i32 %b, 7
  %r = add i32 %a, %c
  ret i32 %r
}"

theorem not_corr_fvMut : ¬ Corr fvV fvMut :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

theorem not_corrP_fvMut : ¬ CorrP fvP fvMut := fun h => not_corr_fvMut (lower_fv ▸ h.1)

/-! ## By-value aggregate parameters at F2fr

`call_agg.ll` (`@swap` takes and returns `{i32, i32}`) is in F2fr, so `equiv_F2fr` covers it with no
parameter premise. -/

open Equiv.Corr.ExamplesAggParam (aggP aggM corrP_agg) in
theorem inF2fr_callAgg : Equiv.Fragment.InF2fr aggP := by decide +kernel

open Equiv.Corr.ExamplesAggParam (aggP aggM corrP_agg) in
/-- **`equiv_F2fr` on `call_agg.ll`**: a by-value struct parameter and return through F2fr. -/
theorem E2_callAgg (ι : Equiv.Bridge.PtrMap) : E2 ι aggP aggM "call_agg.ll" :=
  RelF2fr.equiv_F2fr ι aggP aggM "call_agg.ll" inF2fr_callAgg corrP_agg
    (by unfold FileOk; decide +kernel)


end Equiv.Whole.F2frExamples
