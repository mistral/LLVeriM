import Equiv.Ops.MainEntryF4Main
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Equiv.Ops.MainEntryF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-!
# `interpreter_main_entry_F4` on a program

`entry_f4.ll` has a global (`@g = global i32 7`), a library
declaration (`putchar`), an intrinsic declaration (`llvm.memset.p0.i64`) and `@main`, which loads
`@g` and prints it. `P` is its dump (`entry_f4.ll.v.ast`, written by `harness/vast.py`), and
`conv_P` its converted `mcfg`.

`entry_F4_P` instantiates every premise of `interpreter_main_entry_F4`: `hba` by `simp`, `hnd`,
`hni` by `decide +kernel`, and `@g`'s initialiser premise `GInit` by `ginit_g`, which evaluates
`i32 7`'s expression and serialisation. At `@main`'s call:

* `@g`'s bytes are `bs7`, `i32 7`'s four bytes (`Holds`);
* the intrinsic `llvm.memset.p0.i64` has no address (C1);
* `putchar` has an address that `F` maps to `putchar_denotation`;
* the heap map is empty and `VHeapBytes` holds.

Mutations: `putchar_bound` shows that the `= none` conjunct separates the intrinsic
from the library declaration: at the same entry state, `putchar`'s lookup is not `none`. Claiming
`bs7.reverse` as `@g`'s bytes fails to elaborate.
`#print axioms entry_F4_P`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MainEntryF4Examples

/-- `entry_f4.ll`. -/
def P : ll_toplevel_entities :=
 [(TLE_Global (mk_global (Name (string.ofString "g")) (TYPE_I 32) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))) false false [])),(TLE_Declaration (mk_declaration (Name (string.ofString "putchar")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "llvm.memset.p0.i64")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none), (TYPE_I 8), (TYPE_I 64), (TYPE_I 1)] false) ([], [[], [], [], []]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/vtests/entry_f4.ll") (8) (7) (8) (23)))]), (((IId (Name (string.ofString "c"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "putchar"))))) [(((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/vtests/entry_f4.ll") (9) (6) (9) (32)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/vtests/entry_f4.ll") (10) (2) (10) (11)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_P : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
      m_globals :=
        [{ g_ident := Name (string.ofString "g"), g_typ := DTYPE_Base (DTYPE_I 32), g_constant := false,
            g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))),
            g_externally_initialized := false, g_alias := false, g_annotations := [] }],
      m_declarations :=
        [{ dc_name := Name (string.ofString "putchar"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "llvm.memset.p0.i64"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[], [], [], []]), dc_attrs := [], dc_annotations := [] }],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g")))) []),
                            [METADATA_File_info { filename := string.ofString "fixtures/vtests/entry_f4.ll", start_line := 8, start_col := 7, end_line := 8, end_col := 23 }]),
                          ((IId (Name (string.ofString "c")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "putchar"))))
                                [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v")))), [])] [] []),
                            [METADATA_File_info { filename := string.ofString "fixtures/vtests/entry_f4.ll", start_line := 9, start_col := 6, end_line := 9, end_col := 32 }])],
                      blk_term :=
                        ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info { filename := string.ofString "fixtures/vtests/entry_f4.ll", start_line := 10, start_col := 2, end_line := 10, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, P, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

/-- The intrinsic declaration, as converted. -/
def dM : declaration dtyp :=
  { dc_name := Name (string.ofString "llvm.memset.p0.i64"), dc_type := DTYPE_Base DTYPE_Pointer,
    dc_param_attrs := ([], [[], [], [], []]), dc_attrs := [], dc_annotations := [] }

/-- `@g`, as converted. -/
def gG : global dtyp :=
  { g_ident := Name (string.ofString "g"), g_typ := DTYPE_Base (DTYPE_I 32),
    g_constant := false, g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))),
    g_externally_initialized := false, g_alias := false, g_annotations := [] }

/-- `@g`'s initial value, `i32 7`, and its bytes. -/
def v7 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 7))
def bs7 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  match Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes (DTYPE_Base (DTYPE_I 32)) v7 none with
  | .raise_ret bs => bs | _ => []

/-- The initialiser premise for `@g`. -/
theorem ginit_g (g : global dtyp) (hg : g = gG) : GInit g v7 bs7 := by
  subst hg
  refine ⟨_, rfl, fun s => ?_, by with_unfolding_all rfl, by with_unfolding_all decide⟩
  simp only [Vellvm.Semantics.Denotation.denote_exp]
  have : Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 32)) (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)) = .raise_ret v7 := by
    with_unfolding_all rfl
  rw [show gG.g_typ = DTYPE_Base (DTYPE_I 32) from rfl, this]
  simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, ITree.pure_eq]
  exact TopRet.ret v7 s

set_option maxRecDepth 100000 in
/-- **`interpreter_main_entry_F4` on `entry_f4.ll`**: at `@main`'s call, `@g`'s four bytes are
`i32 7`'s serialisation `bs7`, the intrinsic `llvm.memset.p0.i64` is unbound, `putchar` is bound to
its library denotation, and the heap map is empty with `VHeapBytes`. -/
theorem entry_F4_P : ∃ (F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation) (s0 : FusedS),
    Holds s0 gG bs7 ∧
    Maps.lookup (Name (string.ofString "llvm.memset.p0.i64")) s0.2.2 = none ∧
    (∃ fv, Maps.lookup (Name (string.ofString "putchar")) s0.2.2 = some fv ∧
      Vellvm.Semantics.Denotation.lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation) ∧
    s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1 := by
  obtain ⟨F, _fv, _a, s0, _h1, _h2, _h3, _h4, _h5, _h6, _h7, _h8, hlib, hint, hh, hv, _h9, hgl⟩ :=
    interpreter_main_entry_F4 P _ _ conv_P
      (by simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses, exp_block_addresses, term_block_addresses, texps_block_addresses])
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (fun _ => (v7, bs7))
      (fun g hg => ginit_g g (List.mem_singleton.1 hg)) (List.mem_singleton_self _) rfl
  refine ⟨F, s0, hgl _ (List.mem_singleton_self _), hint dM (by simp [dM]) (by decide +kernel), ?_, hh, hv⟩
  obtain ⟨fv, h1, h2⟩ := hlib _
    (List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), by decide +kernel⟩)
  exact ⟨fv, by with_unfolding_all exact h1, h2⟩

set_option maxRecDepth 100000 in
/-- **`build_env_split` on `entry_f4.ll`**: from the state after
`main`'s arguments, Vellvm makes three `alloca`s, of sizes 8 (`putchar`), 8 (`main`) and 4 (`@g`),
and none for the intrinsic `llvm.memset.p0.i64`; then one store, of `i32 7` at `i32`.
Mutation: with the sizes `[8, 4]` (one `alloca` dropped) the `decide +kernel` step fails. -/
theorem env_split_P : ∃ (s sA s' : FusedS) (ys : List Equiv.Ops.AllocE) (ws : List (dtyp × (Z × N) × dvalue)),
    TopRet (build_global_environment (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)))) s s' () ∧
    VAllocs s.1 ys sA.1 ∧ VStores sA.1 ws s'.1 ∧
    ys.map (·.2.2) = [8, 8, 4] ∧ ws.map (fun w => (w.1, w.2.2)) = [(DTYPE_Base (DTYPE_I 32), v7)] := by
  obtain ⟨s1, -, -, -, h1⟩ := main_args_run
  obtain ⟨sA, ys, ws, s', r, hva, ht, -, hvs, hst, -, -, -⟩ :=
    build_env_split (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P)))
      (by rw [conv_P]; simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses, exp_block_addresses, term_block_addresses, texps_block_addresses])
      s1 (by rw [conv_P]; decide +kernel) (by rw [conv_P]; decide) (by rw [conv_P]; decide) (fun _ => (v7, bs7))
      (fun g hg => by rw [conv_P] at hg; exact ginit_g g (List.mem_singleton.1 hg)) h1
  refine ⟨s1, sA, s', ys, ws, r, hva, hvs, ?_, ?_⟩
  · rw [ht.sizes, conv_P]; decide +kernel
  · rw [hst.vals, conv_P]; rfl

set_option maxRecDepth 100000 in
/-- **Mutation of `entry_F4_P`'s `= none` conjunct**: with `putchar` in place
of `llvm.memset.p0.i64` it fails, since the library declaration is bound at `@main`'s entry. -/
theorem putchar_bound : ∃ (s0 : FusedS), Holds s0 gG bs7 ∧
    Maps.lookup (Name (string.ofString "putchar")) s0.2.2 ≠ none := by
  obtain ⟨_F, s0, hg, -, ⟨fv, hf, -⟩, -⟩ := entry_F4_P
  exact ⟨s0, hg, by rw [hf]; simp⟩

end Equiv.Ops.MainEntryF4Examples
