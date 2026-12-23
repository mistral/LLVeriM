import Equiv.Whole.ExamplesRunF1

/-!
# P2.4g-defattr (A): definitions with inert function attributes

`FuncRel` relates a definition's attributes by `DefAttrRel` (`Corr/FnAttrs.lean`): the attributes
Vellvm's semantics never reads on a definition (`nounwind`, `optnone`, `noinline`, `nofree`,
`nosync`, `uwtable`, string attributes, …) are dropped on both sides, and F0..F2's deciders admit a
definition whose attributes are all inert (`inertAttrsL`, `Corr/DefAttrs.lean`).

* **Instance** (`data/defattr/defattr.ll`): `@f` carries the attribute group
  `{nofree nosync nounwind uwtable "frame-pointer"="all"}` and `@main` has `noinline nounwind optnone`.
  It is in F1 (`inF1_defattr`, `inF1L_defattr`), `CorrP` holds (`corrP_defattr`), and `equiv_F1`
  applies (`e1_defattr`). Vellvm returns `i32 42` (`obs_defattr`).
* **Mutations.** `defattr_noreturn.ll` puts `noreturn` on `@f`, and `defattr_mem.ll` puts
  `memory(none)` on `@main`. Corr still relates both (`DefAttrRel` relates the attribute lists), but
  neither is in F1 on either side (`not_inF1_*`, `not_inF1L_*`): `noreturn` and `memory(…)` are read
  by LLVM2Lean's semantics, so the fragments keep excluding them.
-/

namespace Equiv.Whole.ExamplesDefAttrs

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Bridge (PtrMap)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

theorem intmap_lookup_add_empty {a : Type} (k : Vellvm.Utils.IntMaps.IM.key) (v : a) :
    Vellvm.Utils.IntMaps.lookup k (Vellvm.Utils.IntMaps.add k v Vellvm.Utils.IntMaps.empty) = some v := by
  simp [Vellvm.Utils.IntMaps.lookup, Vellvm.Utils.IntMaps.add, Vellvm.Utils.IntMaps.empty,
    Vellvm.Utils.IntMaps.IM.find, Vellvm.Utils.IntMaps.IM.add, Vellvm.Utils.IntMaps.IM.empty]

def daP : Equiv.Fragment.Prog := vellvm_ast% "data/defattr/defattr.ll.v.ast"
def daV : VProg := vellvm_prog% "data/defattr/defattr.ll.v.ast"
def daM : LLVM2Lean.IR.Module := ll_file% "data/defattr/defattr.ll"

theorem inF1_defattr : Equiv.Fragment.InF1 daP := by decide +kernel
theorem inF1L_defattr : InF1L daM := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_defattr : lower daP = daV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs daP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs daP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs daP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, intmap_lookup_add_empty, daP, daV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_defattr : CorrP daP daM :=
  ⟨lower_defattr ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_defattr : FileOk "defattr.ll" := by unfold FileOk; decide +kernel

/-- `equiv_F1` on a program whose definitions carry inert attributes. -/
theorem e1_defattr (ι : PtrMap) : E1 ι daP daM "defattr.ll" :=
  equiv_F1 ι daP daM "defattr.ll" inF1_defattr corrP_defattr fileOk_defattr

theorem conv_defattr :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [daP] []))) = daV := lower_defattr

set_option maxRecDepth 200000 in
theorem obs_defattr : ObsV (runV daP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  unfold runV
  vstep [conv_defattr, daV]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-! ## Mutations: `noreturn` and `memory(none)` stay outside F1 -/

def nrP : Equiv.Fragment.Prog := vellvm_ast% "data/defattr/defattr_noreturn.ll.v.ast"
def nrM : LLVM2Lean.IR.Module := ll_file% "data/defattr/defattr_noreturn.ll"
def nrV : VProg := vellvm_prog% "data/defattr/defattr_noreturn.ll.v.ast"
def mmP : Equiv.Fragment.Prog := vellvm_ast% "data/defattr/defattr_mem.ll.v.ast"
def mmM : LLVM2Lean.IR.Module := ll_file% "data/defattr/defattr_mem.ll"

theorem not_inF1_noreturn : ¬ Equiv.Fragment.InF1 nrP := by decide +kernel
theorem not_inF1L_noreturn : ¬ InF1L nrM := by decide +kernel
theorem not_inF1_mem : ¬ Equiv.Fragment.InF1 mmP := by decide +kernel
theorem not_inF1L_mem : ¬ InF1L mmM := by decide +kernel

/-- Corr still relates the `noreturn` mutation (Vellvm's lowered program `nrV`): the exclusion is the
fragment's, not Corr's. -/
theorem corr_noreturn : Corr nrV nrM := corr?_sound' (by decide +kernel)

end Equiv.Whole.ExamplesDefAttrs
