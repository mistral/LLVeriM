import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0023

`differences/D-0023.ll`: `@rd` is `memory(none)` but loads `@g`; Vellvm does not enforce
`memory(...)`, so the two calls read 5 and 7 and the program returns 2. `D0023` is
`differences/D-0023.ll` (from `vellvm -print-ast`, with its source positions),
translated mechanically from Rocq term syntax. The proof is symbolic execution by `vstep`
(`Equiv/Sim/VTactic.lean`): no kernel evaluation of the tree. argv is `["todo"]`, as in the recorded
`D-0023.vellvm-i.json`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0023
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0023.ll`. -/
def D0023 : ll_toplevel_entities :=
 [(TLE_Global (mk_global (Name (string.ofString "g")) (TYPE_I 32) false (some (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))) false false [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "rd")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [FNATTR_Noinline, (FNATTR_Memory [(LOC_Default, ACC_None)])] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (7) (7) (7) (23)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (8) (2) (8) (12)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (11) (2) (11) (21)))]), (((IId (Name (string.ofString "a"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "rd"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (12) (6) (12) (21)))]), (((IVoid (1)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D7 Decimal.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (13) (2) (13) (21)))]), (((IId (Name (string.ofString "b"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "rd"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (14) (6) (14) (21)))]), (((IId (Name (string.ofString "s"))), (INSTR_Op (OP_IBinop (ibinop.Sub false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "b")))) (EXP_Ident (ID_Local (Name (string.ofString "a"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (15) (7) (15) (21)))])] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "s"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0023.ll") (16) (2) (16) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0023 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0023)) = 
  { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
      m_globals :=
        [{ g_ident := Name (string.ofString "g"), g_typ := DTYPE_Base (DTYPE_I 32), g_constant := false,
            g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
            g_externally_initialized := false, g_alias := false, g_annotations := [] }],
      m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "rd"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], []),
                dc_attrs := [FNATTR_Noinline, FNATTR_Memory [(LOC_Default, ACC_None)]], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 11,
                                  start_col := 2, end_line := 11, end_col := 21 }]),
                          ((IId (Name (string.ofString "a")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "rd"))))
                                [] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 12,
                                  start_col := 6, end_line := 12, end_col := 21 }]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 13,
                                  start_col := 2, end_line := 13, end_col := 21 }]),
                          ((IId (Name (string.ofString "b")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "rd"))))
                                [] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 14,
                                  start_col := 6, end_line := 14, end_col := 21 }]),
                          ((IId (Name (string.ofString "s")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "b"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "a")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 15,
                                  start_col := 7, end_line := 15, end_col := 21 }])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "s"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0023.ll", start_line := 16,
                                start_col := 2, end_line := 16, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0023, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0023, Vellvm side**: the program returns 2. -/
theorem obs_D0023 : ObsV (interpreter [string.ofString "todo"] D0023) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))) := by
  vstep [conv_D0023]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0023
