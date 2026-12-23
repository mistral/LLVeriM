import Equiv.Whole.AARelocWitnessF6Adm

/-!
# Four more `NoRelocObs` per-arm programs

The per-arm list of the relocation route's observation premise (`NoRelocObs`), in
`AARelocWitnessF6`'s pattern. For each
F6 program `X`: `inF6_X`, `lower_X`, `corrP_X` and `start_X`. Like `AARelocWitnessF6`, this file
states nothing about `NoRelocObs`.

* `witness_ret`: the positive instance. Two
  `malloc(8)`s, stores, loads, `add`, two `free`s, `ret i32 %s`. No address reaches an integer, a
  pointer compare or an address-reading `gep`, so the observation is layout-free (harness: 42 on
  both sides).
* `exact_udiv`: `exact.ll` with `udiv exact i64 %a, 16` in
  place of `lshr exact`; `ptrtoint` into an `exact` division.
* `cascade_obs`: `alloca [9 x i8]`, `malloc(8)`,
  `alloca i8`, returns `ptrtoint m - ptrtoint a`; the observed variant of `cascade`.
* `D-0039.ll` (`differences/`): `malloc(8)`, `malloc(16)`, `store`/`load i128 … align 16`.
  It is the ¬InF6 case: `not_inF6_d0039` (its `i128` accesses fail `memTyOk`, `byteWidth` being
  8/16/32/64, and their `align 16` fails `accessAnnOk`; an F6 variant needs `i64`, not only a
  smaller `align`).

`AddrAdmissible`'s heap arm fails on `witness_ret` and `exact_udiv` (`not_addrAdmissible_X`, through
`AARelocWitnessF6Adm.reach_bad_two_malloc8`: both entry blocks start `%p = malloc(8)`,
`%q = malloc(8)`). For `cascade_obs`, whose entry block starts with an `alloca`, that is harness
evidence only, as for `cascade` in `AARelocWitnessF6`.

`Equiv.lean` imports this file. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocWitnessF6More

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

open Equiv.Whole.AARelocWitnessF6

/-! ## `docs/hypotheses/aa-oracle-indep/witness_ret.ll` -/

def witness_retP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/witness_ret.v.ast"
def witness_retV : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/witness_ret.v.ast"
def witness_retM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/witness_ret.ll"
theorem inF6_witness_ret : Equiv.Fragment.InF6 witness_retP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_witness_ret : lower witness_retP = witness_retV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs witness_retP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs witness_retP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs witness_retP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs witness_retP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, witness_retP, witness_retV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_witness_ret : CorrP witness_retP witness_retM :=
  ⟨lower_witness_ret ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_witness_ret : startL witness_retM "witness_ret.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := witness_retM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039-exact/exact_udiv.ll` -/

def exact_udivP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-exact/exact_udiv.v.ast"
def exact_udivV : VProg := vellvm_prog% "fixtures/d0039-exact/exact_udiv.v.ast"
def exact_udivM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-exact/exact_udiv.ll"
theorem inF6_exact_udiv : Equiv.Fragment.InF6 exact_udivP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_exact_udiv : lower exact_udivP = exact_udivV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs exact_udivP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs exact_udivP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs exact_udivP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, exact_udivP, exact_udivV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_exact_udiv : CorrP exact_udivP exact_udivM :=
  ⟨lower_exact_udiv ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_exact_udiv : startL exact_udivM "exact_udiv.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := exact_udivM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0039-cascade/cascade_obs.ll` -/

def cascade_obsP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0039-cascade/cascade_obs.v.ast"
def cascade_obsV : VProg := vellvm_prog% "fixtures/d0039-cascade/cascade_obs.v.ast"
def cascade_obsM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0039-cascade/cascade_obs.ll"
theorem inF6_cascade_obs : Equiv.Fragment.InF6 cascade_obsP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_cascade_obs : lower cascade_obsP = cascade_obsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs cascade_obsP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs cascade_obsP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs cascade_obsP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, cascade_obsP, cascade_obsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_cascade_obs : CorrP cascade_obsP cascade_obsM :=
  ⟨lower_cascade_obs ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_cascade_obs : startL cascade_obsM "cascade_obs.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := cascade_obsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `differences/D-0039.ll`: not F6 -/

/-- `D-0039.ll`, Vellvm's parse. -/
def d0039P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0039.v.ast"

/-- **`D-0039.ll` is not F6**: its `store`/`load i128 … align 16` fail twice, `memTyOk` (`i128` is
not a `byteWidth`, which is 8/16/32/64) and `accessAnnOk` (alignment 16 is not one of 1, 2, 4, 8).
So an `align 8` variant would still be outside F6; an F6 variant needs `i64`. The F6 theorems say
nothing about it. -/
theorem not_inF6_d0039 : ¬ Equiv.Fragment.InF6 d0039P := by decide +kernel

/-! ## `AddrAdmissible`'s heap arm fails on `witness_ret` and `exact_udiv` -/

section Adm
open Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
  Equiv.Whole.AARelocWitnessF6Adm

def witness_retDf : definition dtyp (cfg dtyp) := witness_retV.m_definitions[0]!
def witness_retB0 : block dtyp := (blks (df_instrs witness_retDf))[0]!

set_option maxRecDepth 10000 in
theorem witness_ret_facts : witness_retV.m_definitions = [witness_retDf] ∧
    RM.find (init (df_instrs witness_retDf)) (ocfg_map (blks (df_instrs witness_retDf))) = some witness_retB0 ∧
    df_args witness_retDf = [] ∧
    ∃ m1 m2 c, witness_retB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold witness_retDf witness_retV; rfl, rfl, by unfold witness_retDf witness_retV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_witness_ret : Equiv.Ops.MemInvInitF4.ModF4 (lower witness_retP) witness_retM where
  globals := by rw [lower_witness_ret]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_witness_ret]; decide +kernel
  nodup := by rw [lower_witness_ret]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`witness_ret` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_witness_ret : ¬ AddrAdmissible witness_retP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := witness_ret_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 witness_retP witness_retM witness_retDf witness_retB0 modF4_witness_ret
    (by rw [lower_witness_ret]; decide +kernel) (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def exact_udivDf : definition dtyp (cfg dtyp) := exact_udivV.m_definitions[0]!
def exact_udivB0 : block dtyp := (blks (df_instrs exact_udivDf))[0]!

set_option maxRecDepth 10000 in
theorem exact_udiv_facts : exact_udivV.m_definitions = [exact_udivDf] ∧
    RM.find (init (df_instrs exact_udivDf)) (ocfg_map (blks (df_instrs exact_udivDf))) = some exact_udivB0 ∧
    df_args exact_udivDf = [] ∧
    ∃ m1 m2 c, exact_udivB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold exact_udivDf exact_udivV; rfl, rfl, by unfold exact_udivDf exact_udivV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_exact_udiv : Equiv.Ops.MemInvInitF4.ModF4 (lower exact_udivP) exact_udivM where
  globals := by rw [lower_exact_udiv]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_exact_udiv]; decide +kernel
  nodup := by rw [lower_exact_udiv]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`exact_udiv` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_exact_udiv : ¬ AddrAdmissible exact_udivP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := exact_udiv_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 exact_udivP exact_udivM exact_udivDf exact_udivB0 modF4_exact_udiv
    (by rw [lower_exact_udiv]; decide +kernel) (by rw [lower_exact_udiv]; decide +kernel)
    (by rw [lower_exact_udiv]; decide +kernel) (by rw [lower_exact_udiv]; decide +kernel)
    (by rw [lower_exact_udiv, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold exact_udivDf exact_udivV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

end Adm

end Equiv.Whole.AARelocWitnessF6More
