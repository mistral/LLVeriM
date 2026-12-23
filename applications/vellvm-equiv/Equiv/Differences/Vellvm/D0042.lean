import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0042

`differences/D-0042.ll`: two `malloc(16)`, then `free(p + 16)`. Vellvm's `Free` looks the heap up by address, and `p + 16` is the address of the second block, so it frees that block and the program returns 1. `D0042` is `differences/D-0042.v.ast` (from
`vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.

The other programs are proved the same way below: `free_oob16`, `dfree` and
`dfree_direct` all return `i32 1` in Vellvm, as their `.vellvm-i.json` records.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0042
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0042.v.ast`. -/
def D0042 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0042.ll") (4) (6) (4) (31)))]), (((IId (Name (string.ofString "q"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0042.ll") (5) (6) (5) (31)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0042.ll") (6) (7) (6) (39)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "r"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0042.ll") (6) (39) (7) (25)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0042.ll") (8) (2) (8) (11)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0042 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0042)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0042.ll", start_line := 4,
                                  start_col := 6, end_line := 4, end_col := 31 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0042.ll", start_line := 5,
                                  start_col := 6, end_line := 5, end_col := 31 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0042.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 39 }]),
                          ((IVoid 0,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "r")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0042.ll", start_line := 6,
                                  start_col := 39, end_line := 7, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0042.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0042, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0042, Vellvm side**: Vellvm frees the second block through `p + 16` (its `free` goes by address), so the run returns `i32 1`. -/
theorem obs_D0042 : ObsV (interpreter [string.ofString "todo"] D0042) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0042]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- The Vellvm AST for `free_oob16`. -/
def D0042_free_oob16 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (4) (6) (4) (31)))]), (((IId (Name (string.ofString "q"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (5) (6) (5) (31)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (6) (7) (6) (39)))]), (((IId (Name (string.ofString "eq"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "r")))) (EXP_Ident (ID_Local (Name (string.ofString "q"))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (7) (8) (7) (26)))])] (((IVoid (0)), (TERM_Br ((TYPE_I 1), (EXP_Ident (ID_Local (Name (string.ofString "eq"))))) (Name (string.ofString "a")) (Name (string.ofString "b")))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (8) (2) (8) (31)))]) none), [(mk_block (Name (string.ofString "a")) [] [(((IVoid (1)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "r"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (9) (2) (10) (25)))])] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (11) (2) (11) (11)))]) none), (mk_block (Name (string.ofString "b")) [] [] (((IVoid (3)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/free_oob16.ll") (13) (2) (13) (11)))]) none)])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0042_free_oob16 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0042_free_oob16)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                  start_line := 4, start_col := 6, end_line := 4, end_col := 31 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                  start_line := 5, start_col := 6, end_line := 5, end_col := 31 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                  start_line := 6, start_col := 7, end_line := 6, end_col := 39 }]),
                          ((IId (Name (string.ofString "eq")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "r"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "q")))))),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                  start_line := 7, start_col := 8, end_line := 7, end_col := 26 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "eq"))))
                              (Name (string.ofString "a")) (Name (string.ofString "b"))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                start_line := 8, start_col := 2, end_line := 8, end_col := 31 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "a"), blk_phis := [],
                      blk_code :=
                        [((IVoid 1,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "r")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                  start_line := 9, start_col := 2, end_line := 10, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                start_line := 11, start_col := 2, end_line := 11, end_col := 11 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "b"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 3,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/free_oob16.ll",
                                start_line := 13, start_col := 2, end_line := 13, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0042_free_oob16, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- **D-0042 (free_oob16.ll), Vellvm side**: `free_oob16.ll`: as `D-0042.ll`, but it frees `p + 16` only if it equals `q`, else returns 2. In Vellvm the addresses are equal, so the run frees `q` through `p + 16` and returns `i32 1`. -/
theorem obs_D0042_free_oob16 : ObsV (interpreter [string.ofString "todo"] D0042_free_oob16) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0042_free_oob16]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- The Vellvm AST for `dfree`. -/
def D0042_dfree : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (4) (6) (4) (31)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (4) (31) (5) (25)))]), (((IId (Name (string.ofString "q"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (6) (6) (6) (31)))]), (((IId (Name (string.ofString "eq"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "p")))) (EXP_Ident (ID_Local (Name (string.ofString "q"))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (7) (8) (7) (26)))])] (((IVoid (1)), (TERM_Br ((TYPE_I 1), (EXP_Ident (ID_Local (Name (string.ofString "eq"))))) (Name (string.ofString "a")) (Name (string.ofString "b")))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (8) (2) (8) (31)))]) none), [(mk_block (Name (string.ofString "a")) [] [(((IVoid (2)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (9) (2) (10) (25)))])] (((IVoid (3)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (11) (2) (11) (11)))]) none), (mk_block (Name (string.ofString "b")) [] [] (((IVoid (4)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree.ll") (13) (2) (13) (11)))]) none)])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0042_dfree : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0042_dfree)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree.ll",
                                  start_line := 4, start_col := 6, end_line := 4, end_col := 31 }]),
                          ((IVoid 0,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree.ll",
                                  start_line := 4, start_col := 31, end_line := 5, end_col := 25 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree.ll",
                                  start_line := 6, start_col := 6, end_line := 6, end_col := 31 }]),
                          ((IId (Name (string.ofString "eq")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "q")))))),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree.ll",
                                  start_line := 7, start_col := 8, end_line := 7, end_col := 26 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "eq"))))
                              (Name (string.ofString "a")) (Name (string.ofString "b"))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/dfree.ll",
                                start_line := 8, start_col := 2, end_line := 8, end_col := 31 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "a"), blk_phis := [],
                      blk_code :=
                        [((IVoid 2,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree.ll",
                                  start_line := 9, start_col := 2, end_line := 10, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 3,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/dfree.ll",
                                start_line := 11, start_col := 2, end_line := 11, end_col := 11 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "b"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 4,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/dfree.ll",
                                start_line := 13, start_col := 2, end_line := 13, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0042_dfree, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- **D-0042 (dfree.ll), Vellvm side**: `dfree.ll`: `free(p)`, then `q = malloc(16)` reuses `p`'s address; `p == q`, so it frees `p` again, which frees `q`, and returns `i32 1`. -/
theorem obs_D0042_dfree : ObsV (interpreter [string.ofString "todo"] D0042_dfree) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0042_dfree, Std.TreeMap.maxKey?_eq_getLast?_keys]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- The Vellvm AST for `dfree_direct`. -/
def D0042_dfree_direct : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree_direct.ll") (4) (6) (4) (31)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree_direct.ll") (4) (31) (5) (25)))]), (((IId (Name (string.ofString "q"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree_direct.ll") (6) (6) (6) (31)))]), (((IVoid (1)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree_direct.ll") (6) (31) (7) (25)))])] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0042/dfree_direct.ll") (8) (2) (8) (11)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0042_dfree_direct : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0042_dfree_direct)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree_direct.ll",
                                  start_line := 4, start_col := 6, end_line := 4, end_col := 31 }]),
                          ((IVoid 0,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree_direct.ll",
                                  start_line := 4, start_col := 31, end_line := 5, end_col := 25 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree_direct.ll",
                                  start_line := 6, start_col := 6, end_line := 6, end_col := 31 }]),
                          ((IVoid 1,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0042/dfree_direct.ll",
                                  start_line := 6, start_col := 31, end_line := 7, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0042/dfree_direct.ll",
                                start_line := 8, start_col := 2, end_line := 8, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0042_dfree_direct, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0042 (dfree_direct.ll), Vellvm side**: `dfree_direct.ll`: `free(p)`, `malloc(16)` (which reuses `p`'s address), `free(p)` again: Vellvm frees the new block and the run returns `i32 1`. -/
theorem obs_D0042_dfree_direct : ObsV (interpreter [string.ofString "todo"] D0042_dfree_direct) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0042_dfree_direct, Std.TreeMap.maxKey?_eq_getLast?_keys]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0042

