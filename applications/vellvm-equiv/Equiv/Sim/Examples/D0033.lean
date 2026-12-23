import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0033

`differences/D-0033.ll`: four integer-to-floating-point conversions from integers wider than
the destination's 32 (`float`) or 64 (`double`) bits (`uitofp i33`, `sitofp i64` to `float`;
`uitofp i65`, `sitofp i65` to `double`), each compared bitwise with the correctly rounded value and
or'ed into the result. Vellvm reduces the integer modulo 2^32 or 2^64 (`repr`) before `of_int`
(Conversion.lean:127-151), so none of the four checks holds and `main` returns `i32 0` (correct
rounding gives 15). `D0033` is `differences/D-0033.v.ast` (from `vellvm -print-ast`, mechanically
transcribed), with its source positions. The proof is symbolic execution by `vstep`: no kernel
evaluation of the tree.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

open Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.LLVMAst.terminator Vellvm.Syntax.LLVMAst.metadata Vellvm.Syntax.LLVMAst.toplevel_entity Vellvm.Syntax.LLVMAst.instr_id Vellvm.Syntax.LLVMAst.conversion_type
namespace Equiv.Sim.Examples.D0033
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0033.v.ast`. -/
def D0033 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "a"))), (INSTR_Op (OP_Conversion (CONV_Pure (Uitofp false)) (TYPE_I 33) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 (Decimal.D2 (Decimal.D9 (Decimal.D4 (Decimal.D9 (Decimal.D6 (Decimal.D7 (Decimal.D2 (Decimal.D9 (Decimal.D7 Decimal.Nil))))))))))))) (TYPE_FP FP_float)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (14) (7) (14) (37)))]), (((IId (Name (string.ofString "ab"))), (INSTR_Op (OP_Conversion CONV_Bitcast (TYPE_FP FP_float) (EXP_Ident (ID_Local (Name (string.ofString "a")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (15) (8) (15) (31)))]), (((IId (Name (string.ofString "ac"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "ab")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D3 (Decimal.D3 (Decimal.D3 (Decimal.D7 (Decimal.D8 (Decimal.D8 (Decimal.D6 (Decimal.D7 (Decimal.D2 Decimal.Nil)))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (16) (8) (16) (35)))]), (((IId (Name (string.ofString "a1"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "ac")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (17) (8) (17) (26)))]), (((IId (Name (string.ofString "b"))), (INSTR_Op (OP_Conversion (CONV_Pure Sitofp) (TYPE_I 64) (EXP_Integer (Number.IntDecimal (Decimal.Neg (Decimal.D4 (Decimal.D2 (Decimal.D9 (Decimal.D4 (Decimal.D9 (Decimal.D6 (Decimal.D7 (Decimal.D2 (Decimal.D9 (Decimal.D7 Decimal.Nil))))))))))))) (TYPE_FP FP_float)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (18) (7) (18) (38)))]), (((IId (Name (string.ofString "bb"))), (INSTR_Op (OP_Conversion CONV_Bitcast (TYPE_FP FP_float) (EXP_Ident (ID_Local (Name (string.ofString "b")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (19) (8) (19) (31)))]), (((IId (Name (string.ofString "bc"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "bb")))) (EXP_Integer (Number.IntDecimal (Decimal.Neg (Decimal.D8 (Decimal.D1 (Decimal.D3 (Decimal.D6 (Decimal.D9 (Decimal.D4 (Decimal.D9 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (20) (8) (20) (35)))]), (((IId (Name (string.ofString "b1"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "bc")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (21) (8) (21) (26)))]), (((IId (Name (string.ofString "b2"))), (INSTR_Op (OP_IBinop (Shl false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "b1")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (22) (8) (22) (22)))]), (((IId (Name (string.ofString "c"))), (INSTR_Op (OP_Conversion (CONV_Pure (Uitofp false)) (TYPE_I 65) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D8 (Decimal.D4 (Decimal.D4 (Decimal.D6 (Decimal.D7 (Decimal.D4 (Decimal.D4 (Decimal.D0 (Decimal.D7 (Decimal.D3 (Decimal.D7 (Decimal.D0 (Decimal.D9 (Decimal.D5 (Decimal.D5 (Decimal.D1 (Decimal.D6 (Decimal.D1 (Decimal.D7 Decimal.Nil))))))))))))))))))))))) (TYPE_FP FP_double)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (23) (7) (23) (48)))]), (((IId (Name (string.ofString "cb"))), (INSTR_Op (OP_Conversion CONV_Bitcast (TYPE_FP FP_double) (EXP_Ident (ID_Local (Name (string.ofString "c")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (24) (8) (24) (32)))]), (((IId (Name (string.ofString "cc"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "cb")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 (Decimal.D8 (Decimal.D9 (Decimal.D5 (Decimal.D4 (Decimal.D1 (Decimal.D2 (Decimal.D7 (Decimal.D9 (Decimal.D4 (Decimal.D9 (Decimal.D5 (Decimal.D1 (Decimal.D7 (Decimal.D2 (Decimal.D9 (Decimal.D1 (Decimal.D5 (Decimal.D2 Decimal.Nil))))))))))))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (25) (8) (25) (44)))]), (((IId (Name (string.ofString "c1"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "cc")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (26) (8) (26) (26)))]), (((IId (Name (string.ofString "c2"))), (INSTR_Op (OP_IBinop (Shl false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "c1")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D2 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (27) (8) (27) (22)))]), (((IId (Name (string.ofString "d"))), (INSTR_Op (OP_Conversion (CONV_Pure Sitofp) (TYPE_I 65) (EXP_Integer (Number.IntDecimal (Decimal.Neg (Decimal.D1 (Decimal.D8 (Decimal.D4 (Decimal.D4 (Decimal.D6 (Decimal.D7 (Decimal.D4 (Decimal.D4 (Decimal.D0 (Decimal.D7 (Decimal.D3 (Decimal.D7 (Decimal.D0 (Decimal.D9 (Decimal.D5 (Decimal.D5 (Decimal.D1 (Decimal.D6 (Decimal.D1 (Decimal.D5 Decimal.Nil))))))))))))))))))))))) (TYPE_FP FP_double)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (28) (7) (28) (49)))]), (((IId (Name (string.ofString "db"))), (INSTR_Op (OP_Conversion CONV_Bitcast (TYPE_FP FP_double) (EXP_Ident (ID_Local (Name (string.ofString "d")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (29) (8) (29) (32)))]), (((IId (Name (string.ofString "dc"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "db")))) (EXP_Integer (Number.IntDecimal (Decimal.Neg (Decimal.D4 (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D9 (Decimal.D5 (Decimal.D9 (Decimal.D2 (Decimal.D4 (Decimal.D1 (Decimal.D9 (Decimal.D0 (Decimal.D3 (Decimal.D0 (Decimal.D4 (Decimal.D6 (Decimal.D6 (Decimal.D5 (Decimal.D6 Decimal.Nil))))))))))))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (30) (8) (30) (45)))]), (((IId (Name (string.ofString "d1"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "dc")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (31) (8) (31) (26)))]), (((IId (Name (string.ofString "d2"))), (INSTR_Op (OP_IBinop (Shl false false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "d1")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D3 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (32) (8) (32) (22)))]), (((IId (Name (string.ofString "r1"))), (INSTR_Op (OP_IBinop (ibinop.Or false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "a1")))) (EXP_Ident (ID_Local (Name (string.ofString "b2"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (33) (8) (33) (23)))]), (((IId (Name (string.ofString "r2"))), (INSTR_Op (OP_IBinop (ibinop.Or false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "r1")))) (EXP_Ident (ID_Local (Name (string.ofString "c2"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (34) (8) (34) (23)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_IBinop (ibinop.Or false) (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "r2")))) (EXP_Ident (ID_Local (Name (string.ofString "d2"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (35) (7) (35) (22)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0033.ll") (36) (2) (36) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0033 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0033)) =
    { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "a")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Uitofp false)) (DTYPE_Base (DTYPE_I 33))
                                  (EXP_Integer
                                    (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7.D9.D2.D7.D6.D9.D4.D9.D2.D4)))
                                  (DTYPE_Base (DTYPE_FP FP_float)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 14,
                                  start_col := 7, end_line := 14, end_col := 37 }]),
                          ((IId (Name (string.ofString "ab")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base (DTYPE_FP FP_float))
                                  (EXP_Ident (ID_Local (Name (string.ofString "a")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 15,
                                  start_col := 8, end_line := 15, end_col := 31 }]),
                          ((IId (Name (string.ofString "ac")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "ab"))))
                                  (EXP_Integer
                                    (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D7.D6.D8.D8.D7.D3.D3.D3.D1))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 16,
                                  start_col := 8, end_line := 16, end_col := 35 }]),
                          ((IId (Name (string.ofString "a1")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "ac")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 17,
                                  start_col := 8, end_line := 17, end_col := 26 }]),
                          ((IId (Name (string.ofString "b")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure Sitofp) (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Integer
                                    (Number.IntDecimal (Decimal.Neg Decimal.Nil.D7.D9.D2.D7.D6.D9.D4.D9.D2.D4)))
                                  (DTYPE_Base (DTYPE_FP FP_float)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 18,
                                  start_col := 7, end_line := 18, end_col := 38 }]),
                          ((IId (Name (string.ofString "bb")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base (DTYPE_FP FP_float))
                                  (EXP_Ident (ID_Local (Name (string.ofString "b")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 19,
                                  start_col := 8, end_line := 19, end_col := 31 }]),
                          ((IId (Name (string.ofString "bc")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "bb"))))
                                  (EXP_Integer
                                    (Number.IntDecimal (Decimal.Neg Decimal.Nil.D6.D7.D9.D4.D9.D6.D3.D1.D8))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 20,
                                  start_col := 8, end_line := 20, end_col := 35 }]),
                          ((IId (Name (string.ofString "b1")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "bc")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 21,
                                  start_col := 8, end_line := 21, end_col := 26 }]),
                          ((IId (Name (string.ofString "b2")),
                              INSTR_Op
                                (OP_IBinop (Shl false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "b1"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 22,
                                  start_col := 8, end_line := 22, end_col := 22 }]),
                          ((IId (Name (string.ofString "c")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Uitofp false)) (DTYPE_Base (DTYPE_I 65))
                                  (EXP_Integer
                                    (Number.IntDecimal
                                      (Decimal.Pos
                                        Decimal.Nil.D7.D1.D6.D1.D5.D5.D9.D0.D7.D3.D7.D0.D4.D4.D7.D6.D4.D4.D8.D1)))
                                  (DTYPE_Base (DTYPE_FP FP_double)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 23,
                                  start_col := 7, end_line := 23, end_col := 48 }]),
                          ((IId (Name (string.ofString "cb")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Ident (ID_Local (Name (string.ofString "c")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 24,
                                  start_col := 8, end_line := 24, end_col := 32 }]),
                          ((IId (Name (string.ofString "cc")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "cb"))))
                                  (EXP_Integer
                                    (Number.IntDecimal
                                      (Decimal.Pos
                                        Decimal.Nil.D2.D5.D1.D9.D2.D7.D1.D5.D9.D4.D9.D7.D2.D1.D4.D5.D9.D8.D4))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 25,
                                  start_col := 8, end_line := 25, end_col := 44 }]),
                          ((IId (Name (string.ofString "c1")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "cc")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 26,
                                  start_col := 8, end_line := 26, end_col := 26 }]),
                          ((IId (Name (string.ofString "c2")),
                              INSTR_Op
                                (OP_IBinop (Shl false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "c1"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 27,
                                  start_col := 8, end_line := 27, end_col := 22 }]),
                          ((IId (Name (string.ofString "d")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure Sitofp) (DTYPE_Base (DTYPE_I 65))
                                  (EXP_Integer
                                    (Number.IntDecimal
                                      (Decimal.Neg
                                        Decimal.Nil.D5.D1.D6.D1.D5.D5.D9.D0.D7.D3.D7.D0.D4.D4.D7.D6.D4.D4.D8.D1)))
                                  (DTYPE_Base (DTYPE_FP FP_double)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 28,
                                  start_col := 7, end_line := 28, end_col := 49 }]),
                          ((IId (Name (string.ofString "db")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Ident (ID_Local (Name (string.ofString "d")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 29,
                                  start_col := 8, end_line := 29, end_col := 32 }]),
                          ((IId (Name (string.ofString "dc")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "db"))))
                                  (EXP_Integer
                                    (Number.IntDecimal
                                      (Decimal.Neg
                                        Decimal.Nil.D6.D5.D6.D6.D4.D0.D3.D0.D9.D1.D4.D2.D9.D5.D9.D7.D2.D3.D4))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 30,
                                  start_col := 8, end_line := 30, end_col := 45 }]),
                          ((IId (Name (string.ofString "d1")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "dc")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 31,
                                  start_col := 8, end_line := 31, end_col := 26 }]),
                          ((IId (Name (string.ofString "d2")),
                              INSTR_Op
                                (OP_IBinop (Shl false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "d1"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 32,
                                  start_col := 8, end_line := 32, end_col := 22 }]),
                          ((IId (Name (string.ofString "r1")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Or false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "a1"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "b2")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 33,
                                  start_col := 8, end_line := 33, end_col := 23 }]),
                          ((IId (Name (string.ofString "r2")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Or false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "r1"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "c2")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 34,
                                  start_col := 8, end_line := 34, end_col := 23 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Or false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "r2"))))
                                  (EXP_Ident (ID_Local (Name (string.ofString "d2")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 35,
                                  start_col := 7, end_line := 35, end_col := 22 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0033.ll", start_line := 36,
                                start_col := 2, end_line := 36, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0033, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0033, Vellvm side**: Vellvm's run of `differences/D-0033.ll` returns `i32 0`. -/
theorem obs_D0033 : ObsV (interpreter [] D0033) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0033]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0033
