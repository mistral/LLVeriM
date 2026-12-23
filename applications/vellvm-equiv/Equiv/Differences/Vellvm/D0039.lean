import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0039

`differences/D-0039.ll`: two `malloc`s, then an `align 16` store into the second block: Vellvm's `malloc` aligns to 8, so the second block is 8 mod 16 and the store is UB. `D0039` is `differences/D-0039.v.ast` (from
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

namespace Equiv.Differences.Vellvm.D0039
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0039.v.ast`. -/
def D0039 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0039.ll") (7) (6) (7) (30)))]), (((IId (Name (string.ofString "q"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0039.ll") (8) (6) (8) (31)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 128), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0039.ll") (9) (2) (9) (32)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 128) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0039.ll") (10) (7) (10) (34)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Trunc false false)) (TYPE_I 128) (EXP_Ident (ID_Local (Name (string.ofString "v")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0039.ll") (11) (7) (11) (27)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0039.ll") (12) (2) (12) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0039 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0039)) =
    { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] }],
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
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0039.ll", start_line := 7,
                                  start_col := 6, end_line := 7, end_col := 30 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0039.ll", start_line := 8,
                                  start_col := 6, end_line := 8, end_col := 31 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 128), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0039.ll", start_line := 9,
                                  start_col := 2, end_line := 9, end_col := 32 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 128))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0039.ll", start_line := 10,
                                  start_col := 7, end_line := 10, end_col := 34 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Trunc false false)) (DTYPE_Base (DTYPE_I 128))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0039.ll", start_line := 11,
                                  start_col := 7, end_line := 11, end_col := 27 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0039.ll", start_line := 12,
                                start_col := 2, end_line := 12, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0039, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0039, Vellvm side**: two `malloc`s, then an `align 16` store into the second block: Vellvm's `malloc` aligns to 8, so the second block is 8 mod 16 and the store is UB. -/
theorem obs_D0039 : ObsV (interpreter [string.ofString "todo"] D0039) (.fin {} .ub) := by
  vstep [conv_D0039]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0039

