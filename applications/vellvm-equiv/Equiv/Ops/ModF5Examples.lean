import Equiv.Ops.ModF5
import Equiv.Ops.MemInvInitF4ModExamples
import Equiv.Ops.MemInvInitF4Examples2

/-!
# `ModF4`'s F5 clause and `modF4_of_inF5` on programs (rule-6 instances)

1. **Instance.** `data/f5-corr/double_global.ll`: `@d = global double 2.5`, loaded by
   `@main` and converted with `fptosi` (Vellvm's `-i` result: `i32 2`). It is in F5 (`inF5_D`)
   and not in F4 (`not_inF4_D`: `memTyOk 4` has no floating-point type), and `CorrP` holds
   (`corrP_D`). `@d` is not in `ModF4.ok`'s F4 clause (`not_okF4_D`: `double` is not `byteTy`)
   but is in its F5 clause (`ok_D`). `modF4_D : ModF4 (lower PD) mD` by `modF4_of_inF5`.
2. **Mutation (`x86_fp80`).** `@d` retyped `x86_fp80` (`qX`): neither clause holds
   (`not_ok_x80`: `memTyD5` and `byteTy` both reject the leaf), so `ModF4 qX m` fails for every
   `m` (`not_modF4_x80`). Vellvm's reader rejects `x86_fp80` leaves (`LoadLeaves`,
   MemAggLoad.lean:494-500) and Vellvm has no `x86_fp80` values.
3. **Mutation (pointer global).** `MemInvInitF4Examples2.not_modF4_ptr` (`@p = global ptr @g`)
   still holds with the disjunction: `ptr` is neither `byteTy` nor `memTyD5`. So is
   `MemInvInitF4ModExamples.not_modF4_PB`. They are restated here (`not_modF4_ptr'`,
   `not_modF4_PB'`) so this file lists every mutation.

Everything is checked by `decide +kernel` or `simp`.
-/

set_option autoImplicit false

namespace Equiv.Ops.ModF5Examples

open Equiv Equiv.Corr Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Ops.MemInvInitF4 Equiv.Ops.GInitF5

set_option linter.unusedSimpArgs false

@[local simp] theorem typ_to_dtyp_I' (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_FP' (env) (f) : typ_to_dtyp env (TYPE_FP f) = DTYPE_Base (DTYPE_FP f) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer' (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function' (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-! ## Instance: `double_global.ll` -/

def PD : Equiv.Fragment.Prog := vellvm_ast% "data/f5-corr/double_global.ll.v.ast"
def VD : VProg := vellvm_prog% "data/f5-corr/double_global.ll.v.ast"
def mD : LLVM2Lean.IR.Module := ll_file% "data/f5-corr/double_global.ll"

theorem inF5_D : Equiv.Fragment.InF5 PD := by decide +kernel
/-- The pair is new at F5: F4 has no floating-point memory type. -/
theorem not_inF4_D : ¬ Equiv.Fragment.InF4 PD := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_D : lower PD = VD := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PD) =
    some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PD = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, PD, VD, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_D : CorrP PD mD :=
  ⟨lower_D ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-- `@d : double` is not in `ModF4.ok`'s F4 clause (`byteTy double = false`). -/
theorem not_okF4_D : ∀ g ∈ VD.m_globals, ¬ OkF4 g := by
  intro g hg h
  have hb : VD.m_globals.all (fun g => !Equiv.Ops.LayoutMemTy.byteTy g.g_typ) = true := by
    decide +kernel
  have h1 := List.all_eq_true.1 hb g hg
  have h2 := h.2
  simp [h2] at h1

/-- `@d : double = 2.5` is in `ModF4.ok`'s F5 clause. -/
theorem ok_D : ∀ g ∈ VD.m_globals, OkF5 (VD.m_globals.map (·.g_ident)) g := by
  have h : VD.m_globals.all (fun g => Equiv.Corr.memTyD5 g.g_typ &&
      (match g.g_exp with
       | some e => Equiv.Corr.atomD5 (VD.m_globals.map (·.g_ident)) e
       | none => true)) = true := by decide +kernel
  intro g hg
  have h' := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true] at h'
  refine ⟨fun e he => ?_, h'.1⟩
  rw [he] at h'; exact h'.2

theorem modF4_D : ModF4 (lower PD) mD := modF4_of_inF5 inF5_D corrP_D

/-! ## Mutation: an `x86_fp80` global -/

/-- `x86_fp80`. -/
def x80 : dtyp := .DTYPE_Base (.DTYPE_FP .FP_x86_fp80)

theorem memTyD5_x80 : Equiv.Corr.memTyD5 x80 = false := by decide +kernel
theorem byteTy_x80 : Equiv.Ops.LayoutMemTy.byteTy x80 = false := by decide +kernel

/-- An `x86_fp80` global is in neither clause of `ModF4.ok`. -/
theorem not_ok_x80 (gl : List global_id) (g : global dtyp) (h : g.g_typ = x80) :
    ¬ (OkF4 g ∨ OkF5 gl g) := by
  rintro (h' | h')
  · have h2 := h'.2; rw [h, byteTy_x80] at h2; cases h2
  · have h2 := h'.2; rw [h, memTyD5_x80] at h2; cases h2

/-- `double_global.ll`'s `@d` retyped `x86_fp80`. -/
def qX : VProg := { VD with m_globals := VD.m_globals.map fun g => { g with g_typ := x80 } }

theorem not_modF4_x80 (m : LLVM2Lean.IR.Module) : ¬ ModF4 qX m := by
  intro h
  have hne : qX.m_globals ≠ [] := by decide +kernel
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
  have ht : g.g_typ = x80 := by
    obtain ⟨g0, -, rfl⟩ := List.mem_map.1 hg; rfl
  exact not_ok_x80 _ g ht (h.ok g hg)

/-! ## Mutations: pointer globals (unchanged by the disjunction) -/

theorem not_modF4_ptr' : ¬ ModF4 MemInvInitF4Examples2.qPtr MemInvInitF4Examples2.mPtr :=
  MemInvInitF4Examples2.not_modF4_ptr

theorem not_modF4_PB' :
    ¬ ModF4 (lower MemInvInitF4ModExamples.PB) MemInvInitF4ModExamples.mB :=
  MemInvInitF4ModExamples.not_modF4_PB

end Equiv.Ops.ModF5Examples
