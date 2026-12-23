import Equiv.Whole.E3Examples
import Equiv.Whole.GlobalAlignF4

/-!
# The Vellvm side of D-0053

`differences/D-0053.ll`: `@a = global i8 1`, `@g = global {i8} { i8 5 }` (no `align`), then
`load i8, ptr @g, align 8` in `@main`, which returns the zero-extended byte. Vellvm allocates each
global with `alloca (g_typ g) 1 none` (`allocate_global`, Vellvm/Semantics/TopLevel.lean), so `@g`
gets `{i8}`'s preferred alignment, 1, and lands one byte after `@a` (address 33). `assert_alignment`
fails on the `align 8` load: UB "Load with overestimated alignment.", as the `.vellvm-i.json`
beside it records.

The control `g_struct.ll` is the same program without `@a`: `@g` is then Vellvm's first global, at
an 8-aligned address, and `@main` returns `i32 5` (the mutation's other side, `obs_D0053_ctl`).

The programs are Vellvm's own parses (`vellvm -print-ast`), read by `vellvm_ast%`/`vellvm_prog%`.
The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`), which runs the global
allocation and initialisation as well as `@main`.
-/

namespace Equiv.Differences.Vellvm.D0053
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

@[local simp] theorem t2d_Struct_i8 (env) :
    typ_to_dtyp env (TYPE_Struct [TYPE_I 8]) = DTYPE_Struct false [DTYPE_Base (DTYPE_I 8)] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

-- D-0053.ll's parse and its lowering are `GlobalAlignF4`'s (`d53P`, `d53V`, `lower_d53`).
open Equiv.Whole.GlobalAlignF4 (d53P d53V lower_d53)
/-- The control `g_struct.ll`, Vellvm's parse. -/
def d53cP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0053/g_struct.v.ast"
def d53cV : VProg := vellvm_prog% "fixtures/d0053/g_struct.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d53c : lower d53cP = d53cV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d53cP, d53cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **D-0053, Vellvm side**: the `align 8` load of `@g`, placed 1-aligned right after `@a`, is UB. -/
theorem obs_D0053 : ObsV (runV d53P) (.fin {} .ub) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d53P] []))) = d53V from lower_d53, d53V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control** (`g_struct.ll`, `@g` alone): the same load succeeds and `@main` returns `i32 5`. -/
theorem obs_D0053_ctl : ObsV (runV d53cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d53cP] []))) = d53cV from lower_d53c, d53cV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0053
