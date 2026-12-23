import Equiv.Corr.FragmentExamples

/-!
# `CorrP` with by-value aggregate and vector parameters and returns

`ProtoRel` relates each definition's prototype by `TyRel` after `typ_to_dtyp`, at any type; its
checker `protoRel?` knew only integers, pointers and `void` (`typToTy?`), so a definition taking or
returning a struct or a vector by value was rejected although `TyRel` relates the types. `typToTy?`
now also covers floating-point types, arrays, (packed) structs and vectors of integers, pointers and
floating-point lanes (`typToTy?_sound`). The statement `ProtoRel` is unchanged.

Instances: `call_agg.ll` (a struct `{i32, i32}` passed and returned by value) and `call_vec.ll`
(a `<2 x i32>`), the programs of `data/p3d-programs/F2`. Mutations: the parameter of
`@swap` in Vellvm's prototype changed to `{i32, i64}` and the return of `@dbl` to `<4 x i32>`: a
mutation of the prototype type only, which `lower` does not keep (cf. `not_corrP_ret64`), and which
`ProtoRel` rejects (`not_corrP_swapParam64`, `not_corrP_dblRet4`).
-/

namespace Equiv.Corr.ExamplesAggParam

open Equiv.Corr
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

set_option linter.unusedSimpArgs false

/-! ## `typ_to_dtyp` on the types of the examples -/

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Struct (env) (fs) :
    typ_to_dtyp env (TYPE_Struct fs) = DTYPE_Struct false (fs.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp only [typ_to_dtyp_base_option]
  rw [map_In_eq_map (typ_to_dtyp env) fs]
@[local simp] theorem typ_to_dtyp_Vector_I (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]

def aggP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/call_agg.ll.v.ast"
def aggV : VProg := vellvm_prog% "data/p3d-programs/F2/call_agg.ll.v.ast"
def aggM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/call_agg.ll"
def vecP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/call_vec.ll.v.ast"
def vecV : VProg := vellvm_prog% "data/p3d-programs/F2/call_vec.ll.v.ast"
def vecM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/call_vec.ll"

theorem callee_attrs_agg_swap :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "swap")) (callee_attrs aggP) = some ([], [[]]) :=
  rfl
theorem callee_attrs_agg_main :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs aggP) = some ([], []) :=
  rfl

set_option maxRecDepth 10000 in
theorem lower_agg : lower aggP = aggV := by
  have hf := callee_attrs_agg_swap; have hm := callee_attrs_agg_main
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs aggP = C at hf hm ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at hf hm
  simp [hf, aggP, aggV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem callee_attrs_vec_dbl :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "dbl")) (callee_attrs vecP) = some ([], [[]]) :=
  rfl
theorem callee_attrs_vec_main :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs vecP) = some ([], []) :=
  rfl

set_option maxRecDepth 10000 in
theorem lower_vec : lower vecP = vecV := by
  have hf := callee_attrs_vec_dbl; have hm := callee_attrs_vec_main
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs vecP = C at hf hm ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at hf hm
  simp [hf, vecP, vecV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

/-- `call_agg.ll`'s prototypes, `{i32, i32} @swap({i32, i32})`, are related. -/
theorem protoRel_agg : ProtoRel aggP aggM := protoRel?_sound (by decide +kernel)
/-- `call_vec.ll`'s prototypes, `<2 x i32> @dbl(<2 x i32>)`, are related. -/
theorem protoRel_vec : ProtoRel vecP vecM := protoRel?_sound (by decide +kernel)

/-- The whole relation `CorrP` holds on both programs. -/
theorem corrP_agg : CorrP aggP aggM :=
  ⟨lower_agg ▸ corr?_sound' (by decide +kernel), protoRel_agg⟩
theorem corrP_vec : CorrP vecP vecM :=
  ⟨lower_vec ▸ corr?_sound' (by decide +kernel), protoRel_vec⟩

/-! ## Mutations -/

/-- Replace the prototype type of the definitions of `p` by `f` of it. -/
def mutProto (f : typ → typ) : Equiv.Fragment.Prog → Equiv.Fragment.Prog :=
  List.map fun
    | .TLE_Definition d => .TLE_Definition { d with df_prototype := { d.df_prototype with
        dc_type := f d.df_prototype.dc_type } }
    | tle => tle

/-- `@swap`'s parameter becomes `{i32, i64}` (`@main`'s prototype has no parameter). -/
def swapParam64 : typ → typ
  | TYPE_Function r [TYPE_Struct [a, _]] va => TYPE_Function r [TYPE_Struct [a, TYPE_I 64]] va
  | t => t

/-- `@dbl`'s return type becomes `<4 x i32>` (`@main` returns `i32`, untouched). -/
def dblRet4 : typ → typ
  | TYPE_Function (TYPE_Vector _ t) ps va => TYPE_Function (TYPE_Vector 4 t) ps va
  | t => t

/-- The checker rejects both mutants. -/
theorem protoRel?_swapParam64 : protoRel? (mutProto swapParam64 aggP) aggM = false := by
  decide +kernel
theorem protoRel?_dblRet4 : protoRel? (mutProto dblRet4 vecP) vecM = false := by
  decide +kernel

/-- `{i32, i64}` is not related to LLVM2Lean's `{i32, i32}`: `ProtoRel` (hence `CorrP`) fails. -/
theorem not_protoRel_swapParam64 : ¬ ProtoRel (mutProto swapParam64 aggP) aggM := by
  rintro ⟨-, h⟩
  have hx := h _ (List.getElem_mem
    (l := (Equiv.Fragment.defs (mutProto swapParam64 aggP)).zip aggM.funcs.toList) (n := 0)
    (by decide +kernel))
  obtain ⟨-, r, ps, va, hty, -, -, hps⟩ := hx
  have hd : (((Equiv.Fragment.defs (mutProto swapParam64 aggP)).zip aggM.funcs.toList)[0]'
      (by decide +kernel)).1.df_prototype.dc_type =
      TYPE_Function (TYPE_Struct [TYPE_I 32, TYPE_I 32]) [TYPE_Struct [TYPE_I 32, TYPE_I 64]] false :=
    rfl
  rw [hd] at hty
  injection hty with _ hps'
  subst hps'
  have hfp : (((Equiv.Fragment.defs (mutProto swapParam64 aggP)).zip aggM.funcs.toList)[0]'
      (by decide +kernel)).2.ty.params = [.struct false [.int 32, .int 32]] := by decide +kernel
  rw [hfp] at hps
  simp at hps
  cases hps with
  | cons h1 _ => cases h1 with
    | struct _ _ _ h2 => cases h2 with
      | cons _ h3 => cases h3 with
        | cons h4 _ => cases h4

/-- `<4 x i32>` is not related to LLVM2Lean's `<2 x i32>`: `ProtoRel` (hence `CorrP`) fails. -/
theorem not_protoRel_dblRet4 : ¬ ProtoRel (mutProto dblRet4 vecP) vecM := by
  rintro ⟨-, h⟩
  have hx := h _ (List.getElem_mem
    (l := (Equiv.Fragment.defs (mutProto dblRet4 vecP)).zip vecM.funcs.toList) (n := 0)
    (by decide +kernel))
  obtain ⟨-, r, ps, va, hty, -, hr, -⟩ := hx
  have hd : (((Equiv.Fragment.defs (mutProto dblRet4 vecP)).zip vecM.funcs.toList)[0]'
      (by decide +kernel)).1.df_prototype.dc_type =
      TYPE_Function (TYPE_Vector 4 (TYPE_I 32)) [TYPE_Vector 2 (TYPE_I 32)] false :=
    rfl
  rw [hd] at hty
  injection hty with hr'
  subst hr'
  have hfr : (((Equiv.Fragment.defs (mutProto dblRet4 vecP)).zip vecM.funcs.toList)[0]'
      (by decide +kernel)).2.ty.ret = .vec 2 (.int 32) := by decide +kernel
  rw [hfr] at hr
  simp at hr
  cases hr

theorem not_corrP_swapParam64 : ¬ CorrP (mutProto swapParam64 aggP) aggM :=
  fun h => not_protoRel_swapParam64 h.2
theorem not_corrP_dblRet4 : ¬ CorrP (mutProto dblRet4 vecP) vecM :=
  fun h => not_protoRel_dblRet4 h.2

end Equiv.Corr.ExamplesAggParam
