import Equiv.Ops.MemInvInitF4Mod
import Equiv.Corr.Sound
import Equiv.Corr.Literal

/-!
# `modF4_of_inF4` on programs (rule-6 instances of `MemInvInitF4Mod`)

Programs dumped by `harness/vast.py`, with LLVM2Lean's
modules from `ll_file%`/`ll_text%`. Everything is checked by `decide +kernel` or `simp`.

1. **Instance.** `entry_f4.ll` itself is *not* in F4 (`not_inF4_P0`): its `load` has no `align`
   (`accessAnnOk`, D-0003), so `MemInvInitF4Examples.modF4_P` had to prove `ModF4` directly.
   `entry_f4_align.ll` is the same program with `, align 4` on that `load`: `inF4_PA`,
   `corrP_PA`, so `modF4_PA : ModF4 (lower PA) mA` by `modF4_of_inF4`.
2. **Mutation of `InF4`**: `entry_f4_ptrinit.ll` adds `@p = global ptr @g`.
   `CorrP` still holds (`corrP_PB`: LLVM2Lean relates `@g`'s address, `ConstRel.global`), but
   `memTyOk 4 ptr = false` so the program is not in F4 (`not_inF4_PB`), and `ModF4` fails
   (`not_modF4_PB`: `@p`'s type `ptr` is not `byteTy`). So `InF4` cannot be dropped.
3. **Mutation of `CorrP`**: `PA` (in F4) against the module of `define i32 @main() { ret i32 0 }`
   (`mC`, no global): `ModF4` fails (`not_modF4_PA_mC`, the `globals` field), so by
   `modF4_of_inF4` `CorrP PA mC` fails too (`not_corrP_PA_mC`). So `CorrP` cannot be dropped.
-/

namespace Equiv.Ops.MemInvInitF4ModExamples

open Equiv Equiv.Corr Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Ops.MemInvInitF4

@[local simp] theorem typ_to_dtyp_I' (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer' (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function' (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Void' (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option linter.unusedSimpArgs false

/-- `entry_f4.ll` itself is not in F4: its `load i32, ptr @g` has no `align` (`accessAnnOk`,
D-0003). (`MemInvInitF4Examples.modF4_P` proves `ModF4` for it directly.) -/
def P0 : Equiv.Fragment.Prog := vellvm_ast% "fixtures/vtests/entry_f4.ll.v.ast"
theorem not_inF4_P0 : ¬ Equiv.Fragment.InF4 P0 := by decide +kernel

/-- `entry_f4_align.ll`: `entry_f4.ll` with `, align 4` on its `load` (the only change). -/
def PA : Equiv.Fragment.Prog := vellvm_ast% "fixtures/vtests/entry_f4_align.ll.v.ast"
def VA : VProg := vellvm_prog% "fixtures/vtests/entry_f4_align.ll.v.ast"
def mA : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/entry_f4_align.ll"

theorem inF4_PA : Equiv.Fragment.InF4 PA := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_PA : lower PA = VA := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PA) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs PA) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PA = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, PA, VA, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PA : CorrP PA mA :=
  ⟨lower_PA ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem modF4_PA : ModF4 (lower PA) mA := modF4_of_inF4 inF4_PA corrP_PA

/-! Mutation 1 -/
def PB : Equiv.Fragment.Prog := vellvm_ast% "fixtures/vtests/entry_f4_ptrinit.ll.v.ast"
def VB : VProg := vellvm_prog% "fixtures/vtests/entry_f4_ptrinit.ll.v.ast"
def mB : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/entry_f4_ptrinit.ll"

theorem not_inF4_PB : ¬ Equiv.Fragment.InF4 PB := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_PB : lower PB = VB := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PB) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs PB) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PB = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, PB, VB, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PB : CorrP PB mB :=
  ⟨lower_PB ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem not_modF4_PB : ¬ ModF4 (lower PB) mB := by
  intro h
  have hany : VB.m_globals.any (fun g => !Equiv.Ops.LayoutMemTy.byteTy g.g_typ) = true := by
    decide +kernel
  obtain ⟨g, hg, hb⟩ := List.any_eq_true.1 hany
  rw [← lower_PB] at hg
  rcases h.ok g hg with h' | h'
  · simp [h'.2] at hb
  · have hm : VB.m_globals.all (fun g => !Equiv.Corr.memTyD5 g.g_typ || Equiv.Ops.LayoutMemTy.byteTy g.g_typ) = true := by
      decide +kernel
    rw [← lower_PB] at hm
    have := List.all_eq_true.1 hm g hg
    simp [h'.2] at this; simp [this] at hb

/-! Mutation 2 -/
def mC : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {\n  ret i32 0\n}\n"

theorem not_modF4_PA_mC : ¬ ModF4 (lower PA) mC := by
  intro h
  have hg := h.globals
  rw [lower_PA] at hg
  have h1 : VA.m_globals.length = 1 := by decide +kernel
  have h0 : mC.globals.toList = [] := by decide +kernel
  rw [h0] at hg
  revert h1; cases hg

theorem not_corrP_PA_mC : ¬ CorrP PA mC := fun h => not_modF4_PA_mC (modF4_of_inF4 inF4_PA h)

end Equiv.Ops.MemInvInitF4ModExamples
