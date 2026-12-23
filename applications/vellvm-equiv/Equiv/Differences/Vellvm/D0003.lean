import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0003

`differences/D-0003.ll`: Vellvm skips the alignment check of the load through the `inttoptr` pointer at offset 3 (memcasts.ll), reads the bytes across the two `i32` cells and returns 264. `D0003` is `differences/D-0003.ll` (from
`vellvm -print-ast` 7f0610c, with its source positions), translated mechanically from Rocq term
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

namespace Equiv.Differences.Vellvm.D0003
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0003.ll`. -/
def D0003 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "casts")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "arr_ptr"))), (INSTR_Alloca (TYPE_Array (2) ((TYPE_I 32))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (2) (13) (2) (38)))]), (((IId (Name (string.ofString "i64_ptr"))), (INSTR_Op (OP_Conversion CONV_Bitcast (TYPE_Pointer (some (TYPE_Array (2) ((TYPE_I 32))))) (EXP_Ident (ID_Local (Name (string.ofString "arr_ptr")))) (TYPE_Pointer (some (TYPE_I 64)))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (3) (13) (3) (48)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D2 (Decimal.uint.D9 (Decimal.uint.D4 (Decimal.uint.D9 (Decimal.uint.D6 (Decimal.uint.D7 (Decimal.uint.D3 (Decimal.uint.D0 (Decimal.uint.D3 Decimal.uint.Nil)))))))))))))) ((TYPE_Pointer (some (TYPE_I 64))), (EXP_Ident (ID_Local (Name (string.ofString "i64_ptr"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (4) (2) (4) (37)))]), (((IId (Name (string.ofString "ind1"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (2) ((TYPE_I 32))) (((TYPE_Pointer (some (TYPE_Array (2) ((TYPE_I 32))))), (EXP_Ident (ID_Local (Name (string.ofString "arr_ptr")))))) [((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (5) (10) (5) (68)))]), (((IId (Name (string.ofString "ind2"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (2) ((TYPE_I 32))) (((TYPE_Pointer (some (TYPE_Array (2) ((TYPE_I 32))))), (EXP_Ident (ID_Local (Name (string.ofString "arr_ptr")))))) [((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (6) (10) (6) (68)))]), (((IId (Name (string.ofString "v1"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer (some (TYPE_I 32))), (EXP_Ident (ID_Local (Name (string.ofString "ind1"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (7) (8) (7) (28)))]), (((IId (Name (string.ofString "v2"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer (some (TYPE_I 32))), (EXP_Ident (ID_Local (Name (string.ofString "ind2"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (8) (8) (8) (28)))]), (((IId (Name (string.ofString "sum"))), (INSTR_Op (OP_IBinop (ibinop.Add false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "v1")))) (EXP_Ident (ID_Local (Name (string.ofString "v2"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (9) (9) (9) (25)))]), (((IId (Name (string.ofString "iptr"))), (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (TYPE_Pointer (some (TYPE_I 64))) (EXP_Ident (ID_Local (Name (string.ofString "i64_ptr")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (10) (10) (10) (39)))]), (((IId (Name (string.ofString "iptr2"))), (INSTR_Op (OP_IBinop (ibinop.Add false false) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "iptr")))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (11) (11) (11) (27)))]), (((IId (Name (string.ofString "ptr"))), (INSTR_Op (OP_Conversion (CONV_Impure Inttoptr ) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "iptr2")))) (TYPE_Pointer (some (TYPE_I 32)))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (12) (9) (12) (36)))]), (((IId (Name (string.ofString "v3"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer (some (TYPE_I 32))), (EXP_Ident (ID_Local (Name (string.ofString "ptr"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (13) (8) (13) (27)))]), (((IId (Name (string.ofString "sum2"))), (INSTR_Op (OP_IBinop (ibinop.Add false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "sum")))) (EXP_Ident (ID_Local (Name (string.ofString "v3"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (14) (10) (14) (27)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "sum2"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (15) (2) (15) (15)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 64), (TYPE_Pointer (some (TYPE_Pointer (some (TYPE_I 8)))))] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "arcv"))] ((mk_block (Anon (0)) [] [(((IId (Anon (1))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "casts"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (19) (6) (19) (24)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Anon (1))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0003.ll") (20) (2) (20) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0003 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0003)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "casts"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "arr_ptr")),
                              INSTR_Alloca (DTYPE_Array false 2 (DTYPE_Base (DTYPE_I 32)))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 2,
                                  start_col := 13, end_line := 2, end_col := 38 }]),
                          ((IId (Name (string.ofString "i64_ptr")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "arr_ptr"))))
                                  (DTYPE_Base DTYPE_Pointer))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 3,
                                  start_col := 13, end_line := 3, end_col := 48 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 64),
                                  EXP_Integer
                                    (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3.D0.D3.D7.D6.D9.D4.D9.D2.D4)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "i64_ptr")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 4,
                                  start_col := 2, end_line := 4, end_col := 37 }]),
                          ((IId (Name (string.ofString "ind1")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 2 (DTYPE_Base (DTYPE_I 32)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "arr_ptr"))))
                                  [(DTYPE_Base (DTYPE_I 32),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 32),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 5,
                                  start_col := 10, end_line := 5, end_col := 68 }]),
                          ((IId (Name (string.ofString "ind2")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 2 (DTYPE_Base (DTYPE_I 32)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "arr_ptr"))))
                                  [(DTYPE_Base (DTYPE_I 32),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 32),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 6,
                                  start_col := 10, end_line := 6, end_col := 68 }]),
                          ((IId (Name (string.ofString "v1")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "ind1")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 7,
                                  start_col := 8, end_line := 7, end_col := 28 }]),
                          ((IId (Name (string.ofString "v2")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "ind2")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 8,
                                  start_col := 8, end_line := 8, end_col := 28 }]),
                          ((IId (Name (string.ofString "sum")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v1"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v2")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 9,
                                  start_col := 9, end_line := 9, end_col := 25 }]),
                          ((IId (Name (string.ofString "iptr")),
                              INSTR_Op
                                (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "i64_ptr")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 10,
                                  start_col := 10, end_line := 10, end_col := 39 }]),
                          ((IId (Name (string.ofString "iptr2")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "iptr"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 11,
                                  start_col := 11, end_line := 11, end_col := 27 }]),
                          ((IId (Name (string.ofString "ptr")),
                              INSTR_Op
                                (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "iptr2")))) (DTYPE_Base DTYPE_Pointer))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 12,
                                  start_col := 9, end_line := 12, end_col := 36 }]),
                          ((IId (Name (string.ofString "v3")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "ptr")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 13,
                                  start_col := 8, end_line := 13, end_col := 27 }]),
                          ((IId (Name (string.ofString "sum2")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "sum"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v3")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 14,
                                  start_col := 10, end_line := 14, end_col := 27 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "sum2"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 15,
                                start_col := 2, end_line := 15, end_col := 15 }]),
                      blk_comments := none }],
                args := [] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[], []]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "argc"), Name (string.ofString "arcv")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Anon 1),
                              INSTR_Call
                                (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "casts")))) [] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 19,
                                  start_col := 6, end_line := 19, end_col := 24 }])],
                      blk_term :=
                        ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Anon 1)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0003.ll", start_line := 20,
                                start_col := 2, end_line := 20, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "arcv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0003, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0003, Vellvm side**: Vellvm skips the alignment check of the load through the `inttoptr` pointer at offset 3 (memcasts.ll), reads the bytes across the two `i32` cells and returns 264. -/
theorem obs_D0003 : ObsV (interpreter [string.ofString "todo"] D0003) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 264)))) := by
  vstep [conv_D0003]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0003

