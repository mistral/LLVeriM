import Equiv.Sim.VExamples
import Equiv.Corr.Literal
import Equiv.Corr.Fragment
import Equiv.Corr.Lower

/-!
# The Vellvm side of three variant programs

Each theorem below states the recorded `vellvm -i` result beside the program
(`D-NNNN-x.vellvm-i.json`).

- `D-0008-align.ll` (D-0008 with `align 4`): the store to the `constant` global `@c` succeeds, so
  the load returns `i32 0` (`obs_D0008_align`), as `obs_D0008` for D-0008.ll.
- `D-0011-b.ll` (D-0011's second witness): `fadd float -0.0, NaN` is a NaN whose bits make
  `icmp samesign` poison, and `br` on poison is UB "Branching on poison" (`obs_D0011_b`).
- `D-0023-b.ll` (D-0023's `free` variant, `@free` declared `nofree`): Vellvm does not enforce
  `nofree`, so `malloc`, the store and `free` succeed and `@main` returns `i32 0` (`obs_D0023_b`).

The programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep`
(`Equiv/Sim/VTactic.lean`). The run is the Lean interpreter's (`interpreter ["todo"] (link_all [p] [])`, as
`Equiv.Whole.runV`), written out so that this file does not import `Equiv.Whole`.
-/

namespace Equiv.Differences.Vellvm.Variants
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

@[local simp] theorem t2d_FP (env) (f) : typ_to_dtyp env (TYPE_FP f) = DTYPE_Base (DTYPE_FP f) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-- `Vellvm.Utils.IntMaps.lookup` after `add`, as in `D0035SpinCRun.lean` (for `attributes #0`). -/
theorem im_lookup_add {a : Type} (x m : Vellvm.Utils.IntMaps.IM.key) (v : a)
    (M : Vellvm.Utils.IntMaps.IntMap a) :
    Vellvm.Utils.IntMaps.lookup x (Vellvm.Utils.IntMaps.add m v M) =
      if m = x then some v else Vellvm.Utils.IntMaps.lookup x M := by
  have := Std.TreeMap.getElem?_insert (t := M) (k := m) (a := x) (v := v)
  simp only [Equiv.Corr.Lower.im_cmp_eq] at this
  exact this

/-- The Lean interpreter's run of `p` (`Equiv.Whole.runV`'s body). -/
abbrev runV (p : Equiv.Fragment.Prog) : V.Tree :=
  interpreter [string% "todo"] (link_all [p] [])

/-- D-0008-align.ll, Vellvm's parse. -/
def d8aP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0008-align.v.ast"
def d8aV : VProg := vellvm_prog% "differences/D-0008-align.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d8a : lower d8aP = d8aV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d8aP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d8aP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d8aP, d8aV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0008-align, Vellvm side**: the `align 4` store to the `constant` global `@c` succeeds, and
the load returns `i32 0`, as the recorded `vellvm -i` run (`D-0008-align.vellvm-i.json`). -/
theorem obs_D0008_align : ObsV (runV d8aP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d8aP] []))) = d8aV from lower_d8a, d8aV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- D-0011-b.ll, Vellvm's parse. -/
def d11bP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0011-b.v.ast"
def d11bV : VProg := vellvm_prog% "differences/D-0011-b.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d11b : lower d11bP = d11bV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d11bP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d11bP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, d11bP, d11bV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0011-b, Vellvm side**: the `icmp samesign` on the NaN's bits is poison, and the `br` on it
is UB, as the recorded `vellvm -i` run ("Branching on poison", `D-0011-b.vellvm-i.json`). -/
theorem obs_D0011_b : ObsV (runV d11bP) (.fin {} .ub) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d11bP] []))) = d11bV from lower_d11b, d11bV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

/-- D-0023-b.ll, Vellvm's parse. -/
def d23bP : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0023-b.v.ast"
def d23bV : VProg := vellvm_prog% "differences/D-0023-b.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d23b : lower d23bP = d23bV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs d23bP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs d23bP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d23bP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d23bP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, d23bP, d23bV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, im_lookup_add,
    List.any_nil, List.filter_cons]
  all_goals simp (config := {decide := true})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **D-0023-b, Vellvm side**: `@free` is declared `nofree`, which Vellvm does not enforce, so
`@main` returns `i32 0`, as the recorded `vellvm -i` run (`D-0023-b.vellvm-i.json`). -/
theorem obs_D0023_b : ObsV (runV d23bP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d23bP] []))) = d23bV from lower_d23b, d23bV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.Variants
