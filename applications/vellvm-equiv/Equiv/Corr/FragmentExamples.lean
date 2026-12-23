import Equiv.Corr.Fragment
import Equiv.Corr.Examples

/-!
# `CorrP` on corpus programs

Non-vacuity of `CorrP` and of the transfer theorems (b)/(b') of `Equiv.Corr.Fragment`, on two
programs of LLVM2Lean's corpus, `poison_br.ll` (F0) and `recurse.ll` (F1, direct calls): the program
`p` is the dump of Vellvm's OCaml parser (`vellvm_ast%`), the module `m` LLVM2Lean's front end on the
same `.ll` (`ll_file%`).

`lower p` (linking, `resolve_module_refs`, `convert_types`) uses `typ_to_dtyp`, well-founded
recursion the kernel does not unfold, so `lower p = …` is proved by `simp` (`lower_poisonBr`,
`lower_recurse`); the rest is decided by the kernel. A prototype mutation that `lower` erases is
rejected by `ProtoRel` (`not_corrP_ret64`).
-/

namespace Equiv.Corr.FragmentExamples

open Equiv.Corr Equiv.Corr.Examples
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## `typ_to_dtyp` on the types of the examples -/

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-! ## `poison_br.ll` (F0) -/

def poisonBrP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll.v.ast"

theorem inF0_poisonBr : Equiv.Fragment.InF0 poisonBrP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_poisonBr : lower poisonBrP = poisonBrV := by
  simp [lower, poisonBrP, poisonBrV, link_all, resolve_module_refs, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    ft_metadata]

theorem corrP_poisonBr : CorrP poisonBrP poisonBrM :=
  ⟨lower_poisonBr ▸ corr_poison_br, protoRel?_sound (by decide +kernel)⟩

theorem inF0L_poisonBr : InF0L poisonBrM :=
  inF0L_of_corrP (lower_poisonBr ▸ (by decide +kernel : InF0D poisonBrV)) inF0_poisonBr corrP_poisonBr

/-! ## `recurse.ll` (F1) -/

def recurseP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll.v.ast"

theorem inF1_recurse : Equiv.Fragment.InF1 recurseP := by decide +kernel

/-- The callee attributes `resolve_module_refs` merges into the calls (none here). -/
theorem callee_attrs_f :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs recurseP) = some ([], [[]]) :=
  rfl
theorem callee_attrs_main :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs recurseP) = some ([], []) :=
  rfl

set_option maxRecDepth 10000 in
theorem lower_recurse : lower recurseP = recurseV := by
  have hf := callee_attrs_f; have hm := callee_attrs_main
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs recurseP = C at hf hm ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at hf hm
  simp [hf, recurseP, recurseV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

theorem corrP_recurse : CorrP recurseP recurseM :=
  ⟨lower_recurse ▸ corr_recurse, protoRel?_sound (by decide +kernel)⟩

theorem inF1D_recurse : InF1D recurseV := by decide +kernel

theorem inF1L_recurse : InF1L recurseM :=
  inF1L_of_corrP (lower_recurse ▸ inF1D_recurse) inF1_recurse corrP_recurse
example : InF1L recurseM := by decide +kernel

/-! ## A prototype mutation -/


/-- A prototype mutation `lower` erases (`convert_types` keeps only the bodies' types): the
definitions of `recurse.ll` with return type `i64` instead of `i32`. `Corr` cannot see it; `ProtoRel`
rejects it. -/
def ret64 : Equiv.Fragment.Prog → Equiv.Fragment.Prog :=
  List.map fun
    | .TLE_Definition d => .TLE_Definition { d with df_prototype := { d.df_prototype with
        dc_type := match d.df_prototype.dc_type with
          | TYPE_Function _ ps va => TYPE_Function (TYPE_I 64) ps va
          | t => t } }
    | tle => tle

example : protoRel? (ret64 recurseP) recurseM = false := by decide +kernel

theorem callee_attrs_ret64_f :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs (ret64 recurseP)) =
      some ([], [[]]) := rfl
theorem callee_attrs_ret64_main :
    Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs (ret64 recurseP)) =
      some ([], []) := rfl

set_option maxRecDepth 10000 in
/-- `lower` erases the mutation: the lowered program is `recurse.ll`'s. -/
theorem lower_ret64 : lower (ret64 recurseP) = recurseV := by
  have hf := callee_attrs_ret64_f; have hm := callee_attrs_ret64_main
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs (ret64 recurseP) = C at hf hm ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at hf hm
  simp [hf, ret64, recurseP, recurseV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

/-- The mutation is invisible to `Corr`: the mutated program's lowering still corresponds to the
unmutated module. This is why `CorrP` adds `ProtoRel`. -/
theorem corr_ret64 : Corr (lower (ret64 recurseP)) recurseM := lower_ret64 ▸ corr_recurse

theorem not_corrP_ret64 : ¬ CorrP (ret64 recurseP) recurseM := by
  rintro ⟨-, -, h⟩
  have hne : ((Equiv.Fragment.defs (ret64 recurseP)).zip recurseM.funcs.toList) ≠ [] :=
    List.ne_nil_of_length_pos (by decide +kernel)
  obtain ⟨-, r, ps, va, ht, -, hr, -⟩ := h _ (List.head_mem hne)
  have hd : (((Equiv.Fragment.defs (ret64 recurseP)).zip recurseM.funcs.toList).head hne).1.df_prototype.dc_type =
      TYPE_Function (TYPE_I 64) [TYPE_I 32] false := rfl
  have hall : ∀ x ∈ (Equiv.Fragment.defs (ret64 recurseP)).zip recurseM.funcs.toList,
      x.2.ty.ret = .int 32 := by decide +kernel
  have hm := hall _ (List.head_mem hne)
  rw [hd] at ht; cases ht
  rw [typ_to_dtyp_I, hm] at hr
  exact absurd (Equiv.Bridge.toTy?_complete hr) (by decide)

end Equiv.Corr.FragmentExamples
