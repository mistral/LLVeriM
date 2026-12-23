import Equiv.Whole.F2
import Equiv.Corr.ExamplesF2
import Equiv.FragmentXExamples
import Equiv.Corr.ExamplesAggParam

/-!
# F2 on `select_vec.ll`: fragment instances, a mutation, and `equiv_F2`

`stage0/coverage/select_vec.ll`: `i32 @main` selects lane by lane on `<2 x i32>`, extracts both
lanes with `extractelement` and returns their sum (5).

* **Instances.** `InF2D (lower selectVecP)` and `InF2L selectVecM` are decided by the kernel, so
  `RelF2`'s premises are not vacuous on a program with vectors in registers.
* **`equiv_F2` on it** (`e1_selectVec_F2`): `InF2` (`FragmentXExamples.inF2_selectVec`), `CorrP`
  (checker plus `protoRel?`) and `FileOk` are decided, so `e1_selectVec_F2` is a
  closed E1 theorem on the propext, Classical.choice and Quot.sound axioms (`equiv_F2` has no
  `sorry`).
* **Mutation.** The program is not in F1 (`not_inF1D_selectVec`, `not_inF1L_selectVec`): F2's
  deciders, not F1's, admit it. `mutAlloca`, a copy that adds a dead `alloca`, leaves F2 on
  both sides (`not_inF2L_mutAlloca`, and `not_inF2D_mutAlloca` on its Vellvm counterpart
  `mutAllocaV`).
* **By-value aggregates and vectors at the call boundary.** `aggParamP` adds
  to `select_vec.ll` a function `i32 @f({i32} %x)` (the body of `@main`); it is in F2
  (`inF2_aggParam`). `equiv_F2` covers `call_agg.ll` (`{i32, i32}` passed to and returned from
  `@swap`, whose fields are read with `extractvalue`) and `call_vec.ll` (`<2 x i32>` passed to and
  returned from `@dbl`): `e1_callAgg_F2`, `e1_callVec_F2`. Mutations: a `ptr` parameter on a
  non-`main` definition leaves F2 on both sides (`not_inF2_aggPtr`, `not_inF2L_swapPtr`), and a
  `noundef` aggregate parameter leaves `InF2L` (`not_inF2L_swapNoundef`; `entryOKa` admits only
  the empty attribute set at a non-integer argument).
-/

namespace Equiv.Whole.F2Examples

open Equiv.Corr Equiv.Corr.ExamplesF2 Equiv.FragmentXExamples
open Equiv.Bridge (PtrMap)

set_option autoImplicit false

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_VectorI (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]; rfl
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option maxRecDepth 10000 in
/-- `lower` uses `typ_to_dtyp` (well-founded), so this is `simp`, as `lower_poisonBr`. -/
theorem lower_selectVec : lower selectVecP = selectVecV := by
  simp [lower, selectVecP, selectVecV, link_all, resolve_module_refs, convert_types, mcfg_of_tle, link,
    PREDEFINED_FUNCTIONS, defines_decl, flip, decl_defined_in, mcfg_of_modul,
    modul_of_toplevel_entities, convert_typ, tfmap, cfg_of_definition, init_of_definition,
    annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of,
    datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs,
    attribute_groups, callee_attrs, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    ft_metadata, ft_exp.ftexp]

theorem inF2D_selectVec : InF2D (lower selectVecP) := lower_selectVec ▸ (by decide +kernel : InF2D selectVecV)
theorem inF2L_selectVec : InF2L selectVecM := by decide +kernel

theorem corrP_selectVec : CorrP selectVecP selectVecM :=
  ⟨lower_selectVec ▸ corr_select_vec, protoRel?_sound (by decide +kernel)⟩

/-- **`equiv_F2` on `select_vec.ll`.** -/
theorem e1_selectVec_F2 (ι : PtrMap) : E1 ι selectVecP selectVecM "select_vec.ll" :=
  equiv_F2 ι selectVecP selectVecM "select_vec.ll" inF2_selectVec corrP_selectVec
    (by unfold FileOk; decide +kernel)

theorem not_inF1D_selectVec : ¬ InF1D (lower selectVecP) := lower_selectVec ▸ (by decide +kernel : ¬ InF1D selectVecV)
theorem not_inF1L_selectVec : ¬ InF1L selectVecM := by decide +kernel

/-- `select_vec.ll` with a dead `alloca` (F3: stack memory). -/
def mutAlloca : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
  %p = alloca i32
  %s = select <2 x i1> <i1 true, i1 false>, <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>
  %a = extractelement <2 x i32> %s, i32 0
  %b = extractelement <2 x i32> %s, i32 1
  %r = add i32 %a, %b
  ret i32 %r
}"

theorem not_inF2L_mutAlloca : ¬ InF2L mutAlloca := by decide +kernel

/-- The Vellvm side of `mutAlloca`: `selectVecV` with a dead `%p = alloca i32` prepended to each
definition's entry block. -/
def mutAllocaV : VProg :=
  { selectVecV with m_definitions := selectVecV.m_definitions.map fun df =>
      { df with df_instrs := { df.df_instrs with blks := df.df_instrs.blks.map fun b =>
          if b.blk_id = df.df_instrs.init then
            { b with blk_code :=
                ((IId (Name (string% "p")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []), []) :: b.blk_code }
          else b } } }

theorem not_inF2D_mutAlloca : ¬ InF2D mutAllocaV := by decide +kernel

/-- `select_vec.ll` plus `define i32 @f({i32} %x)`, whose body is `@main`'s: an aggregate
parameter. -/
def aggParamP : Equiv.Fragment.Prog :=
  selectVecP ++ selectVecP.filterMap fun
    | .TLE_Definition d => some (.TLE_Definition { d with
        df_prototype := { d.df_prototype with
          dc_name := Name (string% "f"),
          dc_type := TYPE_Function (TYPE_I 32) [TYPE_Struct [TYPE_I 32]] false,
          dc_param_attrs := ([], [[]]) },
        df_args := [Name (string% "x")] })
    | _ => none

theorem inF2_aggParam : Equiv.Fragment.InF2 aggParamP := by decide +kernel

/-! ## The call boundary at aggregate and vector types -/

open Equiv.Corr.ExamplesAggParam (aggP aggM vecP vecM corrP_agg corrP_vec mutProto)

theorem inF2_callAgg : Equiv.Fragment.InF2 aggP := by decide +kernel
theorem inF2_callVec : Equiv.Fragment.InF2 vecP := by decide +kernel
theorem inF2L_callAgg : InF2L aggM := by decide +kernel
theorem inF2L_callVec : InF2L vecM := by decide +kernel

/-- **`equiv_F2` on `call_agg.ll`**: a struct passed and returned by value. -/
theorem e1_callAgg_F2 (ι : PtrMap) : E1 ι aggP aggM "call_agg.ll" :=
  equiv_F2 ι aggP aggM "call_agg.ll" inF2_callAgg corrP_agg (by unfold FileOk; decide +kernel)

/-- **`equiv_F2` on `call_vec.ll`**: an integer vector passed and returned by value. -/
theorem e1_callVec_F2 (ι : PtrMap) : E1 ι vecP vecM "call_vec.ll" :=
  equiv_F2 ι vecP vecM "call_vec.ll" inF2_callVec corrP_vec (by unfold FileOk; decide +kernel)

/-- `@swap`'s parameter becomes `ptr`. -/
def swapPtr : typ → typ
  | TYPE_Function r [TYPE_Struct _] va => TYPE_Function r [TYPE_Pointer none] va
  | t => t

/-- A pointer parameter on a non-`main` definition is not in F2 (`tyOk 2`). -/
theorem not_inF2_aggPtr : ¬ Equiv.Fragment.InF2 (mutProto swapPtr aggP) := by decide +kernel

/-- `call_agg.ll` with `@swap` taking `ptr`. -/
def swapPtrM : LLVM2Lean.IR.Module := ll_text% "define i32 @swap(ptr %p) {
  ret i32 0
}

define i32 @main() {
  %q = call i32 @swap(ptr null)
  ret i32 %q
}"

theorem not_inF2L_swapPtr : ¬ InF2L swapPtrM := by decide +kernel

/-- `call_agg.ll` with a `noundef` aggregate parameter on `@swap`. -/
def swapNoundefM : LLVM2Lean.IR.Module := ll_text% "define {i32, i32} @swap({i32, i32} noundef %p) {
  %a = extractvalue {i32, i32} %p, 0
  %b = extractvalue {i32, i32} %p, 1
  %q0 = insertvalue {i32, i32} undef, i32 %b, 0
  %q1 = insertvalue {i32, i32} %q0, i32 %a, 1
  ret {i32, i32} %q1
}

define i32 @main() {
  %p0 = insertvalue {i32, i32} undef, i32 3, 0
  %p1 = insertvalue {i32, i32} %p0, i32 9, 1
  %q = call {i32, i32} @swap({i32, i32} %p1)
  %a = extractvalue {i32, i32} %q, 0
  %b = extractvalue {i32, i32} %q, 1
  %t = mul i32 %a, 10
  %r = add i32 %t, %b
  ret i32 %r
}"

theorem not_inF2L_swapNoundef : ¬ InF2L swapNoundefM := by decide +kernel

end Equiv.Whole.F2Examples
