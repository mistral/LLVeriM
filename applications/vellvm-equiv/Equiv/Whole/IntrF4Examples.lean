import Equiv.Whole.ExamplesRun
import Equiv.Differences.MemKit
import Equiv.Whole.GlueF4
import Equiv.Corr.FragmentExamples
import Equiv.Whole.ExamplesRunCommon

/-!
# Instance and mutation of `IntrAccessOk`

`GlueF4.IntrAccessOk`, the `RunHypF4` conjunct that excludes a memory-intrinsic call accessing
bytes outside `[0, 2^64)` (D-0045), past Vellvm's allocation (D-0026), or writing a `constant` global
(D-0008) (`BadIntrAccess`), on two hand-written programs of `docs/hypotheses/f4-examples/` that
differ only in `@c`'s `constant` keyword:

| program | `memset` of | Vellvm | LLVM2Lean at `Orc.zero` |
|---|---|---|---|
| `memsetvar.ll` | `@c = global [4 x i8]` | `i32 0` | `ret 0` (`var_ret`) |
| `memsetconst.ll` | `@c = constant [4 x i8]` | `i32 0` (no read-only memory) | UB "store to read-only memory" (`const_ub`) |

Both are in F4 with `CorrP`. The Vellvm side of `memsetconst.ll` is the
corpus's `intr_memory_constant_ub.red.ll` record (V `ret`, L UB "store to
read-only memory"); the `.v.ast` dumps here are written in Vellvm's `-print-ast` format.

`memsetconst.ll`'s `memset` is `main`'s first instruction, so it is reachable at the entry
(`VSteps4.refl`), and its destination is `@c`'s allocation: `BadIntrAccess`'s `constant`
disjunct. `intrAccessOk_var` is proved in `IntrF4VarRun.lean` (from `Reach4`'s
`GenvPin` and `VStep4.lib_of_intr`); `not_intrAccessOk_const` needs a concrete `Reach4` from
`interpreter_main_entry_F4` (`IntrF4ConstRun.lean`).
-/

namespace Equiv.Whole.IntrF4Examples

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

/-! ## `memsetvar.ll`: the instance -/

def varP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/memsetvar.v.ast"
def varM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/memsetvar.ll"

theorem inF4_var : Equiv.Fragment.InF4 varP := by decide +kernel
def varV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/memsetvar.v.ast"
set_option maxRecDepth 10000 in
theorem lower_var : lower varP = varV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs varP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memset.p0.i64")) (callee_attrs varP) = some ([], [[], [], [], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs varP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, varP, varV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_var : CorrP varP varM :=
  ⟨lower_var ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero`: the `memset` of the mutable `@c` succeeds and `main` returns `i32 0`. -/
theorem var_ret : retOf (Exec.run {} varM (Exec.callSetup varM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-! ## `memsetconst.ll`: the mutation -/

def constP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/memsetconst.v.ast"
def constM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/memsetconst.ll"

theorem inF4_const : Equiv.Fragment.InF4 constP := by decide +kernel
def constV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/memsetconst.v.ast"
set_option maxRecDepth 10000 in
theorem lower_const : lower constP = constV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs constP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memset.p0.i64")) (callee_attrs constP) = some ([], [[], [], [], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs constP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, constP, constV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_const : CorrP constP constM :=
  ⟨lower_const ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero`: the `memset` writes the read-only `@c`, which is UB. -/
theorem const_ub : ubOf (Exec.run {} constM (Exec.callSetup constM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "store to read-only memory" := by decide +kernel

/-! ## `IntrAccessOk` on the two files -/

-- **Instance** `intrAccessOk_var` (`memsetvar.ll`'s only `memset` writes `4` bytes at offset `0`
-- of the mutable `@c`'s `4`-byte allocation): proved in `IntrF4VarRun.lean`, downstream of the
-- entry facts it needs.

/- **Mutation** `not_intrAccessOk_const : ¬ GlueF4.IntrAccessOk constP` is proved in
`IntrF4ConstRun` (it needs the real entry, `interpreter_main_entry_F4_pre`, which this file's
imports do not reach). -/

end Equiv.Whole.IntrF4Examples
