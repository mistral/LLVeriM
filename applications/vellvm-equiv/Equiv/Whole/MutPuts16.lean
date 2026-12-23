import Equiv.Whole.MutPutsEntryKey

/-!
# `mut_puts16.ll`: the 16-aligned control of `mut_puts.ll`

`docs/hypotheses/aa-oracle-indep/mut_puts16.ll` is `mut_puts.ll` with `@buf = global [8 x i8]`
instead of `[16 x i8]`: Vellvm's entry memory ends 8 bytes lower, so `%p = malloc(8)` lands at a
16-aligned base. This file loads it (`inF6_mut_puts16`, `lower_mut_puts16`, `corrP_mut_puts16`,
`modF4_mut_puts16`, in `AARelocWitnessF6`'s pattern), states its entry block's code
(`mut_puts16_code`, the same instructions as `mut_puts.ll`'s), and proves its entry key with
`MutPutsEntryKey.entry_nk8_gen`:

- `mut_puts16_entry_nk8`: at every `Entry6` of `mut_puts16.ll`, the next 8-aligned key is `64`.
  Vellvm's keys at the entry are `build_main_args`' (`a4`), `@puts`'s and `@main`'s slots
  (`[24, 40)`) and `@buf` (`[40, 48)`), so the greatest key is `47`; the varargs block is at
  `[48, 60)`, and `alignTo 60 8 = 64`, which is `0 mod 16`.

Falsification check: Vellvm's interpreter prints `@` (byte `64`) on `mut_puts16.ll`
(`mut_puts16.vellvm-i.json`), the low byte of `%p`.

Consumer: `AARelocSink.LinkPutsExamples.relocLinkPuts_mut_puts16_mut` (the mutation of rule 6's
`puts` link). No `sorry`, no `native_decide`.
-/
namespace Equiv.Whole.MutPuts16
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Whole.AARelocSinkF6LoadPuts (bufId putsNm storePB putsC)
open Equiv.Whole.MutPutsEntryKey (xPuts xMain S0G entry_nk8_gen)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option autoImplicit false

/-! ## Loading -/

def mut_puts16P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/aa-oracle-indep/mut_puts16.v.ast"
def mut_puts16V : VProg := vellvm_prog% "docs/hypotheses/aa-oracle-indep/mut_puts16.v.ast"
def mut_puts16M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/aa-oracle-indep/mut_puts16.ll"
theorem inF6_mut_puts16 : Equiv.Fragment.InF6 mut_puts16P := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_mut_puts16 : lower mut_puts16P = mut_puts16V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs mut_puts16P) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs mut_puts16P) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs mut_puts16P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs mut_puts16P = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, mut_puts16P, mut_puts16V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_mut_puts16 : CorrP mut_puts16P mut_puts16M :=
  ⟨lower_mut_puts16 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem modF4_mut_puts16 : Equiv.Ops.MemInvInitF4.ModF4 (lower mut_puts16P) mut_puts16M where
  globals := by rw [lower_mut_puts16]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_mut_puts16]; decide +kernel
  nodup := by rw [lower_mut_puts16]; decide +kernel
  noKernel := by decide +kernel

/-! ## `@main`, `@buf` and `@puts` -/

def mut_puts16Df : definition dtyp (cfg dtyp) := mut_puts16V.m_definitions[0]!
def mut_puts16B0 : block dtyp := (blks (df_instrs mut_puts16Df))[0]!

set_option maxRecDepth 10000 in
theorem mut_puts16_facts : mut_puts16V.m_definitions = [mut_puts16Df] ∧
    RM.find (init (df_instrs mut_puts16Df)) (ocfg_map (blks (df_instrs mut_puts16Df))) = some mut_puts16B0 ∧
    df_args mut_puts16Df = [] := by
  refine ⟨by unfold mut_puts16Df mut_puts16V; rfl, rfl, by unfold mut_puts16Df mut_puts16V; rfl⟩

set_option maxRecDepth 10000 in
/-- `@main`'s entry block: the two mallocs, the store to `@buf`, the `@puts` call (as in
`mut_puts.ll`). -/
theorem mut_puts16_code : ∃ m1 m2 mS mC c, mut_puts16B0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: storePB mS :: putsC mC :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `@buf = global [8 x i8] zeroinitializer`. -/
def bufG16 : global dtyp := mut_puts16V.m_globals[0]!

set_option maxRecDepth 10000 in
/-- `@buf` is a global of the lowered module, of store size `8`. -/
theorem bufG16_facts : bufG16 ∈ (lower mut_puts16P).m_globals ∧ bufG16.g_ident = bufId ∧
    Equiv.Ops.MainEntryF4.SS bufG16.g_typ = 8 := by
  rw [lower_mut_puts16]
  refine ⟨by unfold bufG16 mut_puts16V; exact List.mem_cons_self .., by unfold bufG16 mut_puts16V; rfl,
    by decide +kernel⟩

/-- `@puts` is a library function of `mut_puts16.ll`. -/
theorem hmemL16 : (putsNm, Vellvm.Semantics.Libraries.puts_denotation) ∈
    Vellvm.Semantics.Libraries.library_functions (lower mut_puts16P).m_declarations := by
  rw [lower_mut_puts16]
  unfold Vellvm.Semantics.Libraries.library_functions
  refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
  decide +kernel

/-! ## The entry key -/

def mp16D0 : declaration dtyp := mut_puts16V.m_declarations[0]!
def mp16D1 : declaration dtyp := mut_puts16V.m_declarations[1]!

set_option maxRecDepth 100000 in
theorem mp16_eD : (lower mut_puts16P).m_declarations ++ (lower mut_puts16P).m_definitions.map df_prototype =
    [mp16D0, mp16D1, mut_puts16Df.df_prototype] := by
  rw [lower_mut_puts16, mut_puts16_facts.1]
  have h1 : mut_puts16V.m_declarations.length = 2 := by decide +kernel
  unfold mp16D0 mp16D1
  match e1 : mut_puts16V.m_declarations, h1 with
  | [d0, d1], _ => rfl

set_option maxRecDepth 100000 in
theorem mp16_globs : (lower mut_puts16P).m_globals = [bufG16] := by
  rw [lower_mut_puts16]
  have h1 : mut_puts16V.m_globals.length = 1 := by decide +kernel
  show _ = [mut_puts16V.m_globals[0]!]
  match e1 : mut_puts16V.m_globals, h1 with
  | [g], _ => rfl

set_option maxRecDepth 100000 in
/-- `S0G bufG16`'s keys are in `(0, 48)` (computed). -/
theorem S016_all : (Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV (S0G bufG16))).all
    (fun x => decide (0 < x.1.toInt ∧ x.1.toInt < 48)) = true := by
  unfold S0G MutPutsEntryKey.envG Equiv.Ops.MainEntryF4.allocBind MutPutsEntryKey.s4
  simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- `@buf`'s last byte `47` is present in `S0G bufG16`. -/
theorem S016_find47 : read_byte_raw_mem (Equiv.Ops.memV (S0G bufG16)) (Z.ofInt 47) ≠ none := by
  unfold S0G MutPutsEntryKey.envG Equiv.Ops.MainEntryF4.allocBind MutPutsEntryKey.s4
  simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem S016_le {z : Z} (h : read_byte_raw_mem (Equiv.Ops.memV (S0G bufG16)) z ≠ none) : z.toInt ≤ 47 := by
  obtain ⟨b, hb⟩ : ∃ b, read_byte_raw_mem (Equiv.Ops.memV (S0G bufG16)) z = some b := by
    cases h' : read_byte_raw_mem (Equiv.Ops.memV (S0G bufG16)) z with
    | none => exact absurd h' h
    | some b => exact ⟨b, rfl⟩
  have := List.all_eq_true.1 S016_all _ (Equiv.Bridge.IM_mem_elements hb)
  simp at this
  omega

/-- **`mut_puts16.ll`'s entry key** (the exact Vellvm entry memory): at every `Entry6` of
`mut_puts16.ll`, the next 8-aligned key is `64` (greatest key `47`, the varargs block at
`[48, 60)`). So `%p = malloc(8)` is at `64 ≡ 0 mod 16`. -/
theorem mut_puts16_entry_nk8 {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 mut_puts16P (F, fv, a, s0, x0)) : (nk8 x0.st).toInt = 64 := by
  obtain ⟨hdf, -, hargs⟩ := mut_puts16_facts
  rw [entry_nk8_gen mut_puts16P mut_puts16M mp16D0 mp16D1 mut_puts16Df.df_prototype bufG16 mut_puts16Df
    mp16_eD mp16_globs (by rw [lower_mut_puts16]; decide +kernel) modF4_mut_puts16
    (by unfold mp16D0; decide +kernel) (by unfold mp16D1 xPuts; decide +kernel)
    (by unfold xMain; rw [Equiv.Sim.VMainF1.main_str]; unfold mut_puts16Df mut_puts16V; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [lower_mut_puts16, hdf]) hargs 47 (by omega) S016_find47 (fun z h => S016_le h) he]
  decide

end Equiv.Whole.MutPuts16
