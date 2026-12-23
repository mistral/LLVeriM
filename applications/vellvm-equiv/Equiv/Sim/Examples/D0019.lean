import Equiv.Sim.VExamples
import Equiv.Sim.VLoad

/-!
# The Vellvm side of D-0019

`differences/D-0019.ll`: `main` stores `Hello world!` byte by byte in an `alloca [13 x i8]`
(through `getelementptr` with `i64` indices) and returns `puts`'s result. Vellvm's `puts`
(`Libraries.puts_denotation`) writes the string and a newline to stdout and returns `i8 0`, an `i8`
for a function declared `i32`. `D0019` is `differences/D-0019.ll` (from
`vellvm -print-ast`), with its source positions. The proof is symbolic execution by `vstep`, with
the re-typing dsimprocs of `Equiv.Sim.VRetype` for the `getelementptr` indices and the stored bytes.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples

namespace Equiv.Sim.Examples.D0019
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0019 : ll_toplevel_entities :=
[(TLE_Declaration (mk_declaration (Name (string.ofString "puts")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_Pointer (some (TYPE_I 8)))] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer (some (TYPE_Pointer (some (TYPE_I 8)))))] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon 0) [] [(((IId (Name (string.ofString "str"))), (INSTR_Alloca (TYPE_Array (13) ((TYPE_I 8))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 4 11 4 27))]), (((IId (Name (string.ofString "p0"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 5 10 5 64))]), (((IVoid 0), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 (Decimal.uint.D2 Decimal.uint.Nil)))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p0"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 6 4 6 24))]), (((IId (Name (string.ofString "p1"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 7 10 7 64))]), (((IVoid 1), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 (Decimal.uint.D1 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p1"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 8 4 8 25))]), (((IId (Name (string.ofString "p2"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 9 10 9 64))]), (((IVoid 2), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 (Decimal.uint.D8 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p2"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 10 4 10 25))]), (((IId (Name (string.ofString "p3"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 11 10 11 64))]), (((IVoid 3), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 (Decimal.uint.D8 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p3"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 12 4 12 25))]), (((IId (Name (string.ofString "p4"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 13 10 13 64))]), (((IVoid 4), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D1 (Decimal.uint.D1 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p4"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 14 4 14 25))]), (((IId (Name (string.ofString "p5"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D5 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 15 10 15 64))]), (((IVoid 5), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 (Decimal.uint.D2 Decimal.uint.Nil)))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p5"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 16 4 16 24))]), (((IId (Name (string.ofString "p6"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D6 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 17 10 17 64))]), (((IVoid 6), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D1 (Decimal.uint.D9 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p6"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 18 4 18 25))]), (((IId (Name (string.ofString "p7"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 19 10 19 64))]), (((IVoid 7), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D1 (Decimal.uint.D1 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p7"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 20 4 20 25))]), (((IId (Name (string.ofString "p8"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 21 10 21 64))]), (((IVoid 8), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D1 (Decimal.uint.D4 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p8"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 22 4 22 25))]), (((IId (Name (string.ofString "p9"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D9 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 23 10 23 64))]), (((IVoid 9), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 (Decimal.uint.D8 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p9"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 24 4 24 25))]), (((IId (Name (string.ofString "p10"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 Decimal.uint.Nil))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 25 11 25 66))]), (((IVoid 10), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 (Decimal.uint.D0 Decimal.uint.Nil))))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p10"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 26 4 26 26))]), (((IId (Name (string.ofString "p11"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D1 Decimal.uint.Nil))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 27 11 27 66))]), (((IVoid 11), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 (Decimal.uint.D3 Decimal.uint.Nil)))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p11"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 28 4 28 25))]), (((IId (Name (string.ofString "p12"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Array (13) ((TYPE_I 8))) (((TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))), (EXP_Ident (ID_Local (Name (string.ofString "str")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D2 Decimal.uint.Nil))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 29 11 29 66))]), (((IVoid 12), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))) ((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p12"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 30 4 30 24))]), (((IId (Name (string.ofString "p"))), (INSTR_Op (OP_Conversion CONV_Bitcast (TYPE_Pointer (some (TYPE_Array (13) ((TYPE_I 8))))) (EXP_Ident (ID_Local (Name (string.ofString "str")))) (TYPE_Pointer (some (TYPE_I 8)))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 31 9 31 39))]), (((IId (Name (string.ofString "ans"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "puts"))))) [(((TYPE_Pointer (some (TYPE_I 8))), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 32 10 32 33))])] (((IVoid 13), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "ans"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0019.ll") 33 4 33 16))]) none), [])))]


open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0019 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0019)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "puts"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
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
                        [((IId (Name (string.ofString "str")),
                              INSTR_Alloca (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 4,
                                  start_col := 11, end_line := 4, end_col := 27 }]),
                          ((IId (Name (string.ofString "p0")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 5,
                                  start_col := 10, end_line := 5, end_col := 64 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D7)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p0")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 6,
                                  start_col := 4, end_line := 6, end_col := 24 }]),
                          ((IId (Name (string.ofString "p1")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 7,
                                  start_col := 10, end_line := 7, end_col := 64 }]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1.D0.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p1")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 8,
                                  start_col := 4, end_line := 8, end_col := 25 }]),
                          ((IId (Name (string.ofString "p2")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 9,
                                  start_col := 10, end_line := 9, end_col := 64 }]),
                          ((IVoid 2,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8.D0.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p2")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 10,
                                  start_col := 4, end_line := 10, end_col := 25 }]),
                          ((IId (Name (string.ofString "p3")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 11,
                                  start_col := 10, end_line := 11, end_col := 64 }]),
                          ((IVoid 3,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8.D0.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p3")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 12,
                                  start_col := 4, end_line := 12, end_col := 25 }]),
                          ((IId (Name (string.ofString "p4")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 13,
                                  start_col := 10, end_line := 13, end_col := 64 }]),
                          ((IVoid 4,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1.D1.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p4")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 14,
                                  start_col := 4, end_line := 14, end_col := 25 }]),
                          ((IId (Name (string.ofString "p5")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 15,
                                  start_col := 10, end_line := 15, end_col := 64 }]),
                          ((IVoid 5,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D3)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p5")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 16,
                                  start_col := 4, end_line := 16, end_col := 24 }]),
                          ((IId (Name (string.ofString "p6")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 17,
                                  start_col := 10, end_line := 17, end_col := 64 }]),
                          ((IVoid 6,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9.D1.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p6")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 18,
                                  start_col := 4, end_line := 18, end_col := 25 }]),
                          ((IId (Name (string.ofString "p7")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 19,
                                  start_col := 10, end_line := 19, end_col := 64 }]),
                          ((IVoid 7,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1.D1.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p7")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 20,
                                  start_col := 4, end_line := 20, end_col := 25 }]),
                          ((IId (Name (string.ofString "p8")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 21,
                                  start_col := 10, end_line := 21, end_col := 64 }]),
                          ((IVoid 8,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4.D1.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p8")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 22,
                                  start_col := 4, end_line := 22, end_col := 25 }]),
                          ((IId (Name (string.ofString "p9")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 23,
                                  start_col := 10, end_line := 23, end_col := 64 }]),
                          ((IVoid 9,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8.D0.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p9")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 24,
                                  start_col := 4, end_line := 24, end_col := 25 }]),
                          ((IId (Name (string.ofString "p10")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 25,
                                  start_col := 11, end_line := 25, end_col := 66 }]),
                          ((IVoid 10,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D0.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p10")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 26,
                                  start_col := 4, end_line := 26, end_col := 26 }]),
                          ((IId (Name (string.ofString "p11")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 27,
                                  start_col := 11, end_line := 27, end_col := 66 }]),
                          ((IVoid 11,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3.D3)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p11")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 28,
                                  start_col := 4, end_line := 28, end_col := 25 }]),
                          ((IId (Name (string.ofString "p12")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Array false 13 (DTYPE_Base (DTYPE_I 8)))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "str"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 29,
                                  start_col := 11, end_line := 29, end_col := 66 }]),
                          ((IVoid 12,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p12")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 30,
                                  start_col := 4, end_line := 30, end_col := 24 }]),
                          ((IId (Name (string.ofString "p")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "str")))) (DTYPE_Base DTYPE_Pointer))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 31,
                                  start_col := 9, end_line := 31, end_col := 39 }]),
                          ((IId (Name (string.ofString "ans")),
                              INSTR_Call
                                (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "puts"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 32,
                                  start_col := 10, end_line := 32, end_col := 33 }])],
                      blk_term :=
                        ((IVoid 13,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "ans"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0019.ll", start_line := 33,
                                start_col := 4, end_line := 33, end_col := 16 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0019, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
set_option pp.proofs false in
/-- **D-0019, Vellvm side**: Vellvm's run of `differences/D-0019.ll` writes `Hello world!\n` to
stdout and ends with `puts`'s `i8 0` (an `i8` for a function declared `i32`). -/
theorem obs_D0019 : ObsV (interpreter [] D0019)
    (.fin { out := "Hello world!\n".toUTF8.toList } (.ret (DVALUE_I 8 (Integers.repr 8 0)))) := by
  vstepG [conv_D0019]
  vstepG [conv_D0019, vretypePair, vretype, vgepI, vgepH]
  vstepG [conv_D0019, vretypePair, vretype, vgepI, vgepH, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout]
  simp only [ObsV_Tau, ObsV_Vis_stdout]
  refine ⟨{}, ?_, ?_⟩
  · decide +kernel
  · simp only [ObsV_Ret, and_true]

end Equiv.Sim.Examples.D0019
