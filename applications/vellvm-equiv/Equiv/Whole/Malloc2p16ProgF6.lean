import Equiv.Whole.ArgvStrLowNewMallocExamples
import Equiv.Whole.AAIcmpNullProgF6
import Equiv.Whole.HeapGapEntryKey

/-!
# `malloc_2p16.ll`'s Vellvm-side program facts

`docs/hypotheses/malloc_2p16.ll` is `@main(i32 %argc, ptr %argv)` with
`%p = call ptr @malloc(i64 65536)`, an `icmp eq ptr %p, null`, a `zext` and a `ret`. This file holds
the facts about the program that do not depend on an oracle:

* `m2P` / `m2V`: the Vellvm AST and program; `lower_m2 : lower m2P = m2V`; `m2_facts` (one
  definition, no globals, the entry block `m2B0` starts with `mallocI`, two parameters).
* `inF6_m2 : InF6 m2P` and `corrP_m2 : CorrP m2P mallocM` (`mallocM` is LLVM2Lean's front end of the
  same file, `ArgvStrLowNewMallocExamples`), both by kernel evaluation.
* `vpre_m2`: every `VPre` state is `build_main_args`' state `s1` (`AInv [] s1`, memory `a4`) with
  `@main`'s pointer slot (`genv_m2`: `@malloc` is an intrinsic and gets no slot; no globals), so its
  memory is `HeapGapEntryKey.S0` (`vpre_m2_mem`), the same as `heap_gap.ll`'s.

Nothing is assumed: no `axiom`, no `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.Malloc2p16ProgF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-- `malloc_2p16.ll`, Vellvm's AST. -/
def m2P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/memory-layout/malloc_2p16.ll.v.ast"
/-- `malloc_2p16.ll`, Vellvm's program. -/
def m2V : VProg := vellvm_prog% "fixtures/memory-layout/malloc_2p16.ll.v.ast"
/-- `@main`'s definition. -/
def m2Df : definition dtyp (cfg dtyp) := m2V.m_definitions[0]!
/-- `@main`'s entry block. -/
def m2B0 : block dtyp := (blks (df_instrs m2Df))[0]!

/-- The constant `65536`. -/
abbrev c65536 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D6 (Decimal.D5 (Decimal.D5
  (Decimal.D3 (Decimal.D6 Decimal.Nil)))))))
/-- `%p = call ptr @malloc(i64 65536)`. -/
abbrev mallocI (m : List (metadata dtyp)) : Equiv.Whole.RunHypF3.VInstrT :=
  ((IId Equiv.Whole.F6Mutations.pId, INSTR_Call (DTYPE_Base DTYPE_Pointer, Equiv.Whole.F6Mutations.mallocE)
    [((DTYPE_Base (DTYPE_I 64), c65536), [])] [] []), m)

/-- `malloc_2p16.ll` is in F6. -/
theorem inF6_m2 : Equiv.Fragment.InF6 m2P := by decide +kernel

set_option maxRecDepth 10000 in
/-- One definition, no globals, the entry block starts with `mallocI`, two parameters. -/
theorem m2_facts : m2V.m_definitions = [m2Df] ∧ m2V.m_globals = [] ∧
    RM.find (init (df_instrs m2Df)) (ocfg_map (blks (df_instrs m2Df))) = some m2B0 ∧
    (df_args m2Df).length = 2 ∧
    ∃ m1 c, m2B0.blk_code = mallocI m1 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold m2Df m2V; rfl, rfl, rfl, by unfold m2Df m2V; rfl, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
/-- Vellvm's lowering of `m2P` is `m2V`. -/
theorem lower_m2 : lower m2P = m2V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs m2P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs m2P) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs m2P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, m2P, m2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

/-- `malloc_2p16.ll`'s two front ends correspond. -/
theorem corrP_m2 : CorrP m2P ArgvStrLowNewMallocExamples.mallocM :=
  ⟨lower_m2 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

section genv
open Equiv.Ops.MainEntryF4 (TopRet allocBind)
open Equiv.Whole.HeapGapEntryKey (ptrT S0)

/-- `@malloc`'s declaration. -/
def m2D1 : declaration dtyp := m2V.m_declarations[0]!
/-- `@main`'s prototype. -/
def m2D2 : declaration dtyp := m2Df.df_prototype

set_option maxRecDepth 100000 in
theorem m2_eD : (lower m2P).m_declarations ++ (lower m2P).m_definitions.map df_prototype = [m2D1, m2D2] := by
  rw [lower_m2, m2_facts.1]
  have h1 : m2V.m_declarations.length = 1 := by decide +kernel
  unfold m2D1 m2D2
  match e1 : m2V.m_declarations, h1 with
  | [d], _ => rfl

set_option maxRecDepth 100000 in
theorem m2_ba : mcfg_block_addresses (lower m2P) = [] := by
  rw [lower_m2]; decide +kernel

theorem m2D1_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name m2D1) = true := by
  unfold m2D1; decide +kernel

theorem m2D2_name : dc_name m2D2 = Name (string.ofString "main") := by
  rw [Equiv.Sim.VMainF1.main_str]; unfold m2D2 m2Df m2V; rfl

set_option maxRecDepth 100000 in
theorem genv_m2 (s1 : Vellvm.Semantics.InterpretationStack.FusedS) :
    TopRet (build_global_environment (lower m2P)) s1
      (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
  unfold build_global_environment
  rw [m2_eD, m2_ba, show (lower m2P).m_globals = [] by rw [lower_m2]; exact m2_facts.2.1]
  have hd : TopRet (allocate_declarations [m2D1, m2D2]) s1
      (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have r1 : TopRet (allocate_declaration m2D1) s1 s1 () := by
      unfold allocate_declaration; simp only [m2D1_intr, ite_true]; exact TopRet.ret () s1
    have r2 : TopRet (allocate_declaration m2D2) s1 (allocBind s1 (Name (string.ofString "main")) ptrT) () := by
      have hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name m2D2) = false := by
        rw [m2D2_name]; decide +kernel
      unfold allocate_declaration
      simp only [hi, Bool.false_eq_true, ite_false]
      rw [m2D2_name]
      exact TopRet.seq (TopRet.alloca _ 1 none s1 rfl) (TopRet.gwrite _ _ _)
    exact TopRet.seq r1 (TopRet.seq r2 (TopRet.ret () _))
  generalize allocBind s1 (Name (string.ofString "main")) ptrT = s2 at hd ⊢
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s2 s2 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have r1 : TopRet (allocate_globals []) s2 s2 () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  have r2 : TopRet (initialize_globals []) s2 s2 () := by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  exact TopRet.seq hd (TopRet.seq r0 (TopRet.seq r1 r2))

/-- Every `VPre` state of `malloc_2p16.ll`: `build_main_args`' `s1` (with `AInv [] s1`), then
`@main`'s slot. -/
theorem vpre_m2 {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    (hV : Equiv.Ops.MemInvInitF4.VPre (lower m2P) s0) :
    ∃ s1, Equiv.Ops.MainEntryF4.AInv [] s1 ∧ s1.1 = Equiv.Ops.MemInvVOnlyExamples.a4 ∧
      s0 = allocBind s1 (Name (string.ofString "main")) ptrT := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h2 (genv_m2 s1)
  exact ⟨s1, hA, h4, rfl⟩

theorem vpre_m2_mem {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    (hV : Equiv.Ops.MemInvInitF4.VPre (lower m2P) s0) : s0.1 = S0 := by
  obtain ⟨s1, -, h4, rfl⟩ := vpre_m2 hV
  obtain ⟨m, r⟩ := s1
  simp only at h4
  subst h4
  rfl
end genv
end Equiv.Whole.Malloc2p16ProgF6
