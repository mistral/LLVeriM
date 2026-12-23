import Equiv.Whole.F6TypingRetVoid
import Equiv.Whole.F6TypingExamples

/-!
# Rule 6: `RetVoidLeaf` on two programs

* **Instance**: `data/f6-cov/void_call.ll`. `@f` ends in a reachable `ret void` and its only call
  site is `call void @f()`. The program is in F4 and F5 and `CorrP`-related to its LLVM2Lean module
  (`corrP_voidCall`); `callSites` holds `(@f, void, [])` and `@f`'s entry block is a reachable
  `ret void` (`callSites_voidCall`, `retVoid_block_voidCall`), so `retVoid` applies to a real site
  (`retVoid_voidCall`).
* **Mutation**: `data/f6-cov/void_at_i32.ll` (not valid LLVM) calls the same `@f` at `i32`. `TyOkD`
  accepts it (`tyOk_voidAtI32`: `callTyOk` reads only the callee's `ret dt e` arms), but `callSites`
  holds `(@f, i32, [])`, so the leaf with `TyOkD` in place of its premises is false
  (`not_retVoid_tyOk`). Both premises exclude this program: `CorrP` through `TermRel.retVoid` and the
  call's `fty` (`retVoid`'s route), and F4/F5 through `callX`'s `sigX`, which reads the call's type
  against `@f`'s prototype (`not_inF4_voidAtI32`, `not_inF5_voidAtI32`). So on this shape the
  fragment premise alone already gives the conclusion.
-/

namespace Equiv.Whole.F6TypingRetVoidExamples

open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
  Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Whole.F6Typing
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-- `ret void`, as a `Bool` (`terminator` has no `DecidableEq`). -/
def isRetVoid : terminator dtyp → Bool
  | TERM_Ret_void => true
  | _ => false

theorem isRetVoid_eq {t : terminator dtyp} (h : isRetVoid t = true) : t = TERM_Ret_void := by
  cases t <;> simp_all [isRetVoid]

/-! ## Instance: `void_call.ll` -/

def voidCallP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/void_call.ll.v.ast"
def voidCallV : VProg := vellvm_prog% "data/f6-cov/void_call.ll.v.ast"

theorem inF4_voidCall : Equiv.Fragment.InF4 voidCallP := by decide +kernel
theorem inF5_voidCall : Equiv.Fragment.InF5 voidCallP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_voidCall : lower voidCallP = voidCallV := by
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs voidCallP) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs voidCallP = C at h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h1
  simp [h1, voidCallP, voidCallV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

ll_def voidCallM "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define void @f() {
entry:
  ret void
}

define i32 @main() {
entry:
  call void @f()
  ret i32 0
}
"

theorem corrP_voidCall : CorrP voidCallP voidCallM :=
  ⟨lower_voidCall ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- The only call site is `call void @f()`. -/
theorem callSites_voidCall :
    callSites (lower voidCallP) = [(Name (string% "f"), DTYPE_Base DTYPE_Void, [])] := by
  rw [lower_voidCall]; decide +kernel

set_option maxRecDepth 100000 in
/-- `@f`'s entry block is reachable and ends in `ret void`. -/
theorem retVoid_block_voidCall : ∃ d ∈ (lower voidCallP).m_definitions,
    dc_name (df_prototype d) = Name (string% "f") ∧
    ∃ b ∈ reachB (df_instrs d), b.blk_term.1.2 = TERM_Ret_void := by
  have h : ((lower voidCallP).m_definitions.any fun d =>
      decide (dc_name (df_prototype d) = Name (string% "f")) &&
      (reachB (df_instrs d)).any fun b => isRetVoid b.blk_term.1.2) = true := by
    rw [lower_voidCall]; decide +kernel
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hn, b, hb, ht⟩ := h
  exact ⟨d, hd, hn, b, hb, isRetVoid_eq ht⟩

/-- **Instance**: `retVoid` applies to `void_call.ll`'s site, and its conclusion (`void`) holds. -/
theorem retVoid_voidCall : ∀ d ∈ (lower voidCallP).m_definitions, ∀ b ∈ reachB (df_instrs d),
    b.blk_term.1.2 = TERM_Ret_void → ∀ (g : function_id) (t : dtyp) (ts : List dtyp),
    (g, t, ts) ∈ callSites (lower voidCallP) → dc_name (df_prototype d) = g →
    t = DTYPE_Base DTYPE_Void :=
  retVoid voidCallP voidCallM corrP_voidCall (.inl inF4_voidCall)

/-! ## Mutation: `void_at_i32.ll` -/

def voidAtI32P : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/void_at_i32.ll.v.ast"
def voidAtI32V : VProg := vellvm_prog% "data/f6-cov/void_at_i32.ll.v.ast"

/-- The mutation is not in F4: `callX`'s `sigX` reads the call's type against `@f`'s prototype. -/
theorem not_inF4_voidAtI32 : ¬ Equiv.Fragment.InF4 voidAtI32P := by decide +kernel
/-- Nor in F5. -/
theorem not_inF5_voidAtI32 : ¬ Equiv.Fragment.InF5 voidAtI32P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_voidAtI32 : lower voidAtI32P = voidAtI32V := by
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs voidAtI32P) =
      some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs voidAtI32P = C at h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h1
  simp [h1, voidAtI32P, voidAtI32V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 100000 in
/-- `TyOkD` accepts the mutation. -/
theorem tyOk_voidAtI32 : TyOkD (lower voidAtI32P) = true := by
  rw [lower_voidAtI32]; decide +kernel

set_option maxRecDepth 100000 in
theorem callSites_voidAtI32 :
    callSites (lower voidAtI32P) = [(Name (string% "f"), DTYPE_Base (DTYPE_I 32), [])] := by
  rw [lower_voidAtI32]; decide +kernel

set_option maxRecDepth 100000 in
theorem retVoid_block_voidAtI32 : ∃ d ∈ (lower voidAtI32P).m_definitions,
    dc_name (df_prototype d) = Name (string% "f") ∧
    ∃ b ∈ reachB (df_instrs d), b.blk_term.1.2 = TERM_Ret_void := by
  have h : ((lower voidAtI32P).m_definitions.any fun d =>
      decide (dc_name (df_prototype d) = Name (string% "f")) &&
      (reachB (df_instrs d)).any fun b => isRetVoid b.blk_term.1.2) = true := by
    rw [lower_voidAtI32]; decide +kernel
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hn, b, hb, ht⟩ := h
  exact ⟨d, hd, hn, b, hb, isRetVoid_eq ht⟩

/-- `RetVoidLeaf` with `TyOkD` in place of `CorrP` and of the fragment premise. -/
def RetVoidTyOkStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog), TyOkD (lower p) = true →
    ∀ d ∈ (lower p).m_definitions, ∀ b ∈ reachB (df_instrs d),
      b.blk_term.1.2 = TERM_Ret_void →
      ∀ (g : function_id) (t : dtyp) (ts : List dtyp), (g, t, ts) ∈ callSites (lower p) →
        dc_name (df_prototype d) = g → t = DTYPE_Base DTYPE_Void

/-- **Mutation**: with `TyOkD` alone the leaf is false. `void_at_i32.ll` passes `TyOkD`, and its
`ret void` callee `@f` is called at `i32`. `CorrP` and the fragment premise each exclude it. -/
theorem not_retVoid_tyOk : ¬ RetVoidTyOkStmt := by
  intro h
  obtain ⟨d, hd, hn, b, hb, ht⟩ := retVoid_block_voidAtI32
  have := h voidAtI32P tyOk_voidAtI32 d hd b hb ht _ _ _
    (by rw [callSites_voidAtI32]; exact List.mem_singleton_self _) hn
  exact absurd this (by decide)

end Equiv.Whole.F6TypingRetVoidExamples
