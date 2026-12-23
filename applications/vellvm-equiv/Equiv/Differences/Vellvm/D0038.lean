import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0038

`differences/D-0038.ll`: an `i64` load through `inttoptr (ptrtoint @g4 + 4)` spans the globals `@g4` and `@g5`; Vellvm's memory is flat with wildcard provenance, so the load reads the high half of `@g4` and the low half of `@g5`, and `lshr 32` returns the 7 of `@g5`. `D0038` is `differences/D-0038.ll` (from
`vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0038
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0038.ll`. -/
def D0038 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Global (mk_global (Name (string.ofString "g4")) (TYPE_I 64) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 (Decimal.uint.D3 (Decimal.uint.D3 (Decimal.uint.D4 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D7 (Decimal.uint.D0 (Decimal.uint.D5 (Decimal.uint.D2 (Decimal.uint.D1 (Decimal.uint.D7 (Decimal.uint.D7 (Decimal.uint.D5 (Decimal.uint.D1 (Decimal.uint.D5 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D8 Decimal.uint.Nil))))))))))))))))))))))) false false [])),(TLE_Global (mk_global (Name (string.ofString "g5")) (TYPE_I 64) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))) false false [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "a"))), (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (TYPE_Pointer none) (EXP_Ident (ID_Global (Name (string.ofString "g4")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (12) (7) (12) (30)))]), (((IId (Name (string.ofString "b"))), (INSTR_Op (OP_IBinop (ibinop.Add false false) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "a")))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (13) (7) (13) (20)))]), (((IId (Name (string.ofString "p"))), (INSTR_Op (OP_Conversion (CONV_Impure Inttoptr ) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "b")))) (TYPE_Pointer none)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (14) (7) (14) (29)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 64) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (15) (7) (15) (32)))]), (((IId (Name (string.ofString "h"))), (INSTR_Op (OP_IBinop (ibinop.LShr false) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "v")))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 (Decimal.uint.D2 Decimal.uint.Nil)))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (16) (7) (16) (22)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Trunc false false)) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "h")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (17) (7) (17) (26)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0038.ll") (18) (2) (18) (12)))]) none), [])))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0038 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0038)) =
  { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
    m_datalayout :=
      some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
    m_type_defs := [],
    m_globals :=
      [{ g_ident := Name (string.ofString "g4"), g_typ := DTYPE_Base (DTYPE_I 64), g_constant := false,
          g_exp :=
            some
              (EXP_Integer
                (Number.IntDecimal
                  (Decimal.Pos Decimal.Nil.D8.D8.D6.D5.D1.D5.D7.D7.D1.D2.D5.D0.D7.D7.D3.D4.D3.D3.D3))),
          g_externally_initialized := false, g_alias := false, g_annotations := [] },
        { g_ident := Name (string.ofString "g5"), g_typ := DTYPE_Base (DTYPE_I 64), g_constant := false,
          g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))),
          g_externally_initialized := false, g_alias := false, g_annotations := [] }],
    m_declarations := [],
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
                      [((IId (Name (string.ofString "a")),
                            INSTR_Op
                              (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
                                (EXP_Ident (ID_Global (Name (string.ofString "g4")))) (DTYPE_Base (DTYPE_I 64)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 12,
                                start_col := 7, end_line := 12, end_col := 30 }]),
                        ((IId (Name (string.ofString "b")),
                            INSTR_Op
                              (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
                                (EXP_Ident (ID_Local (Name (string.ofString "a"))))
                                (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 13,
                                start_col := 7, end_line := 13, end_col := 20 }]),
                        ((IId (Name (string.ofString "p")),
                            INSTR_Op
                              (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
                                (EXP_Ident (ID_Local (Name (string.ofString "b")))) (DTYPE_Base DTYPE_Pointer))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 14,
                                start_col := 7, end_line := 14, end_col := 29 }]),
                        ((IId (Name (string.ofString "v")),
                            INSTR_Load (DTYPE_Base (DTYPE_I 64))
                              (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                              [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))]),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 15,
                                start_col := 7, end_line := 15, end_col := 32 }]),
                        ((IId (Name (string.ofString "h")),
                            INSTR_Op
                              (OP_IBinop (LShr false) (DTYPE_Base (DTYPE_I 64))
                                (EXP_Ident (ID_Local (Name (string.ofString "v"))))
                                (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D3))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 16,
                                start_col := 7, end_line := 16, end_col := 22 }]),
                        ((IId (Name (string.ofString "r")),
                            INSTR_Op
                              (OP_Conversion (CONV_Pure (Trunc false false)) (DTYPE_Base (DTYPE_I 64))
                                (EXP_Ident (ID_Local (Name (string.ofString "h")))) (DTYPE_Base (DTYPE_I 32)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 17,
                                start_col := 7, end_line := 17, end_col := 26 }])],
                    blk_term :=
                      ((IVoid 0,
                          TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                        [METADATA_File_info
                            { filename := string.ofString "equiv/differences/D-0038.ll", start_line := 18,
                              start_col := 2, end_line := 18, end_col := 12 }]),
                    blk_comments := none }],
              args := [] } }] }
:= by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0038, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0038, Vellvm side**: the load that spans `@g4` and `@g5` succeeds in Vellvm and the program returns 7. -/
theorem obs_D0038 : ObsV (interpreter [string.ofString "todo"] D0038) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  vstep [conv_D0038]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0038
