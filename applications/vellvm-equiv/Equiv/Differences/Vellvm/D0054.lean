import Equiv.Sim.VExamples
import Equiv.Corr.Literal
import Equiv.Corr.Fragment

/-!
# The Vellvm side of D-0054

`differences/D-0054.ll`: `@nm` is `memory(none)` and does `load {}, ptr @g` and
`store {} zeroinitializer, ptr @g`, accesses of no byte; `@main` calls it and returns `i32 3`.
Vellvm does not enforce `memory(...)`, and the zero-byte accesses read and write nothing, so the
program returns 3, as the `.vellvm-i.json` beside it records. The control `D-0054-ctl.ll` (no
`memory(...)` on `@nm`) returns 3 as well (`obs_D0054_ctl`).

The programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`). The run
is the Lean interpreter's (`interpreter ["todo"] (link_all [p] [])`, as `Equiv.Whole.runV`), written out so
that this file does not import `Equiv.Whole`.
-/

namespace Equiv.Differences.Vellvm.D0054
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option linter.unusedSimpArgs false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Struct_nil (env) : typ_to_dtyp env (TYPE_Struct []) = DTYPE_Struct false [] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

/-- The load of `{}` reads no byte: `memory_bytes_to_dvalue` on the empty struct is its one value
(the all-poison case of the reader, `poison_split [] = ([], [])`). The function is well-founded, so
`vstep` needs its equation here. -/
theorem m2d_empty :
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue [] (DTYPE_Struct false []) =
      pure (poison_of_dtyp (DTYPE_Struct false [])) := by
  rw [Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue]; rfl

/-- The `zeroinitializer` of `{}` is the empty struct (`default_dvalue_of_dtyp` is well-founded, so
`vstep` needs its equation here). -/
theorem default_empty :
    default_dvalue_of_dtyp (DTYPE_Struct false []) = pure (DVALUE_Struct false []) := by
  rw [default_dvalue_of_dtyp]; rfl

/-- The Lean interpreter's run of `p` (`Equiv.Whole.runV`'s body). -/
abbrev runV (p : Equiv.Fragment.Prog) : V.Tree :=
  interpreter [string% "todo"] (link_all [p] [])

/-- D-0054.ll, Vellvm's parse. -/
def d54P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0054.v.ast"
def d54V : VProg := vellvm_prog% "differences/D-0054.v.ast"
/-- The control `D-0054-ctl.ll`, Vellvm's parse. -/
def d54cP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0054-ctl.v.ast"
def d54cV : VProg := vellvm_prog% "differences/D-0054-ctl.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d54 : lower d54P = d54V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d54P) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "nm")) (callee_attrs d54P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d54P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d54P, d54V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0054, Vellvm side**: `@nm`'s zero-byte load and store do nothing, and `@main` returns `i32 3`. -/
theorem obs_D0054 : ObsV (runV d54P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d54P] []))) = d54V from lower_d54, d54V, m2d_empty, default_empty]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 10000 in
theorem lower_d54c : lower d54cP = d54cV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d54cP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "nm")) (callee_attrs d54cP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d54cP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d54cP, d54cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **The control** (`D-0054-ctl.ll`, no `memory(...)`): `@main` returns `i32 3` as well. -/
theorem obs_D0054_ctl : ObsV (runV d54cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d54cP] []))) = d54cV from lower_d54c, d54cV, m2d_empty, default_empty]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0054
