import Equiv.Whole.ExamplesRun
import Equiv.Differences.MemKit
import Equiv.Whole.GlueF4
import Equiv.Corr.FragmentExamples
import Equiv.Whole.ExamplesRunCommon

/-!
# Instance and mutation of `PutsDefined`

`GlueF4.PutsDefined`, the `RunHypF4` conjunct that excludes a `puts` reading a byte that is not an
`i8` (`BadPutsByte`), on two hand-written programs of
`docs/hypotheses/f4-examples/`:

| program | `puts` of | Vellvm (`*.vellvm-i.json`) | LLVM2Lean at `Orc.zero` |
|---|---|---|---|
| `putsglobal.ll` | `@s = c"hi\00"` | prints `hi\n`, `i32 0` | `ret 0` (`global_ret`) |
| `putspoison.ll` | `@s = [i8 poison, i8 0]` | `i8_str_index failed with non-DVALUE_I8 poison` (exit 2) | UB "C string: a byte is poison" (`poison_ub`) |

Vellvm's own `tests/undef/io/puts_test1.ll` (`puts` of an uninitialised `alloca`) is outside F4:
`FragX.libArgsOk` takes `puts` only of a named global. Its poison byte
reaches F4 through the global's initialiser, which `globalOk`'s `atomX` admits: that is
`putspoison.ll`. Both programs are in F4 and in F4fr and have `CorrP` (`inF4_*`, `inF4fr_*`,
`corrP_*`). On `putspoison.ll` Vellvm's `puts` `raise`s (a `FailureE`, `noClaim .vFailure` in
`ObsV`), and `Agree` relates no `noClaim` to LLVM2Lean's UB. So the two sides do not agree, and
`RunHypF4` carries `PutsDefined` to exclude that case: `putsglobal.ll` is its instance
(`putsDefined_global`), `putspoison.ll` its mutation (`not_putsDefined_poison`: the call is
`main`'s first instruction and byte `0` of `@s` loads as poison). Both are stated here. Their proofs
need a concrete `Reach4` from `interpreter_main_entry_F4`, as `MallocBound`'s do.
-/

namespace Equiv.Whole.PutsF4Examples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit
attribute [local instance] IPZ IPZTheory
attribute [local simp] ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array
set_option linter.unusedSimpArgs false

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-! ## `putsglobal.ll`: the instance -/

def globalP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/putsglobal.v.ast"
def globalM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/putsglobal.ll"

theorem inF4_global : Equiv.Fragment.InF4 globalP := by decide +kernel
theorem inF4fr_global : Equiv.Fragment.InF4fr globalP := by decide +kernel
def globalV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/putsglobal.v.ast"
set_option maxRecDepth 10000 in
theorem lower_global : lower globalP = globalV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs globalP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs globalP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs globalP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, globalP, globalV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_global : CorrP globalP globalM :=
  ⟨lower_global ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero`: `puts(@s)` writes `hi\n` and `main` returns `i32 0`. -/
theorem global_ret : retOf (Exec.run {} globalM (Exec.callSetup globalM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-! ## `putspoison.ll`: the mutation -/

def poisonP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/putspoison.v.ast"
def poisonM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/putspoison.ll"

theorem inF4_poison : Equiv.Fragment.InF4 poisonP := by decide +kernel
theorem inF4fr_poison : Equiv.Fragment.InF4fr poisonP := by decide +kernel
def poisonV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/putspoison.v.ast"
set_option maxRecDepth 10000 in
theorem lower_poison : lower poisonP = poisonV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs poisonP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs poisonP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs poisonP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, poisonP, poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_poison : CorrP poisonP poisonM :=
  ⟨lower_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero`: `puts` reads the poison byte, which is UB. -/
theorem poison_ub : ubOf (Exec.run {} poisonM (Exec.callSetup poisonM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "C string: a byte is poison" := by decide +kernel

/-! ## `PutsDefined` on the two files -/

/- **Instance** `putsDefined_global : GlueF4.PutsDefined globalP` is proved in
`Equiv/Whole/PutsF4Global.lean`, with no premise: `Reach4`'s `EntryPinF4` gives the entry's `VPre`
and `NoLibHead` makes the `puts` head step only by `LibCallStep`. -/

/- **Mutation** `not_putsDefined_poison : ¬ GlueF4.PutsDefined poisonP` is proved in
`Equiv/Whole/PutsF4Run.lean` (from Vellvm's real entry, `poison_entry_bad`). -/

end Equiv.Whole.PutsF4Examples
