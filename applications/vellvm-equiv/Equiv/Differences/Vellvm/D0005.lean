import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0005

`differences/D-0005.ll`: two live `malloc(0)` results compare equal in Vellvm (it allocates no bytes, so both get the same address), and neither is null, so the program returns 1. `D0005` is `differences/D-0005.ll` (from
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

namespace Equiv.Differences.Vellvm.D0005
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0005.ll`. -/
def D0005 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (4) (6) (4) (30)))]), (((IId (Name (string.ofString "q"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (5) (6) (5) (30)))]), (((IId (Name (string.ofString "c"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "p")))) (EXP_Ident (ID_Local (Name (string.ofString "q"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (6) (7) (6) (25)))]), (((IId (Name (string.ofString "z"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "c")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (7) (7) (7) (24)))]), (((IId (Name (string.ofString "n"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "p")))) EXP_Null))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (8) (7) (8) (27)))]), (((IId (Name (string.ofString "nz"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "n")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (9) (8) (9) (25)))]), (((IId (Name (string.ofString "nz2"))), (INSTR_Op (OP_IBinop (ibinop.Mul false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "nz")))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (10) (9) (10) (23)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_IBinop (ibinop.Add false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "z")))) (EXP_Ident (ID_Local (Name (string.ofString "nz2"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (11) (7) (11) (23)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0005.ll") (12) (2) (12) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0005 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0005)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] }],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[], []]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "argc"), Name (string.ofString "argv")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 4,
                                  start_col := 6, end_line := 4, end_col := 30 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 5,
                                  start_col := 6, end_line := 5, end_col := 30 }]),
                          ((IId (Name (string.ofString "c")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "q")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 25 }]),
                          ((IId (Name (string.ofString "z")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "c")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 24 }]),
                          ((IId (Name (string.ofString "n")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "p")))) EXP_Null)),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 8,
                                  start_col := 7, end_line := 8, end_col := 27 }]),
                          ((IId (Name (string.ofString "nz")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "n")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 9,
                                  start_col := 8, end_line := 9, end_col := 25 }]),
                          ((IId (Name (string.ofString "nz2")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Mul false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "nz"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 10,
                                  start_col := 9, end_line := 10, end_col := 23 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "z"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "nz2")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 11,
                                  start_col := 7, end_line := 11, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0005.ll", start_line := 12,
                                start_col := 2, end_line := 12, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0005, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0005, Vellvm side**: two live `malloc(0)` results compare equal in Vellvm (it allocates no bytes, so both get the same address), and neither is null, so the program returns 1. -/
theorem obs_D0005 : ObsV (interpreter [string.ofString "todo"] D0005) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0005]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0005

