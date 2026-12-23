import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0045

`differences/D-0045.ll`: `store i32 42` to `%x = alloca i32`, two `getelementptr i8` by
`-2^63` (no flags), then `load i32` through the result. Vellvm's `handle_gep_ptr` adds the offset
to the address in `Z` and its executable's addresses are unbounded (`IPtrInfinite.from_Z` has no
modulus), so the load is at `&x - 2^64`, where no byte is allocated: UB, as the
`.vellvm-i.json` beside it records. `D0045` is `differences/D-0045.v.ast` (from `vellvm
-print-ast`, with its source positions), translated mechanically from Rocq term syntax.
The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel evaluation of
the tree.

Proved the same way (`.v.ast` and `.vellvm-i.json` beside each): `scaled.ll` (`obs_D0045_b`, one
`getelementptr i32` by `-2^62`, UB) and the control `back.ll` (`obs_D0045_back`, the pointer goes
to `&x - 2^63` and comes back before the load, `i32 42`): an intermediate address outside
`[0, 2^64)` is harmless, only the access through it is UB. The mutations at the end check that
the ends are not vacuous.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0045
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal

/-- `differences/D-0045.v.ast`. -/
def D0045 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IId (Name (string.ofString "x"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0045.ll") 2 7 2 26))]), (((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D2 Decimal.uint.Nil)))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0045.ll") 3 2 3 31))]), (((IId (Name (string.ofString "w1"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D9 (Decimal.uint.D2 (Decimal.uint.D2 (Decimal.uint.D3 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D2 (Decimal.uint.D0 (Decimal.uint.D3 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D5 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D7 (Decimal.uint.D5 (Decimal.uint.D8 (Decimal.uint.D0 (Decimal.uint.D8 Decimal.uint.Nil)))))))))))))))))))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0045.ll") 4 8 4 58))]), (((IId (Name (string.ofString "w"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "w1")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D9 (Decimal.uint.D2 (Decimal.uint.D2 (Decimal.uint.D3 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D2 (Decimal.uint.D0 (Decimal.uint.D3 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D5 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D7 (Decimal.uint.D5 (Decimal.uint.D8 (Decimal.uint.D0 (Decimal.uint.D8 Decimal.uint.Nil)))))))))))))))))))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0045.ll") 5 7 5 58))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "w"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0045.ll") 6 7 6 32))])] (((IVoid 1), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0045.ll") 7 2 7 12))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0045 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0045)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "x")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0045.ll", start_line := 2,
                                  start_col := 7, end_line := 2, end_col := 26 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D4)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0045.ll", start_line := 3,
                                  start_col := 2, end_line := 3, end_col := 31 }]),
                          ((IId (Name (string.ofString "w1")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer
                                        (Number.IntDecimal
                                          (Decimal.Neg
                                            Decimal.Nil.D8.D0.D8.D5.D7.D7.D4.D5.D8.D6.D3.D0.D2.D7.D3.D3.D2.D2.D9)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0045.ll", start_line := 4,
                                  start_col := 8, end_line := 4, end_col := 58 }]),
                          ((IId (Name (string.ofString "w")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "w1"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer
                                        (Number.IntDecimal
                                          (Decimal.Neg
                                            Decimal.Nil.D8.D0.D8.D5.D7.D7.D4.D5.D8.D6.D3.D0.D2.D7.D3.D3.D2.D2.D9)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0045.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 58 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "w"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0045.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 32 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0045.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0045, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0045, Vellvm side**: two `getelementptr i8` by `-2^63` (offset `-2^64`), then `load i32`: the address is `&x - 2^64` in Vellvm's unbounded addresses, where no byte is allocated; UB ("Reading from unallocated memory."). -/
theorem obs_D0045 : ObsV (interpreter [string.ofString "todo"] D0045) (.fin {} .ub) := by
  vstep [conv_D0045]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

/-- `scaled.v.ast`. -/
def D0045_b : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IId (Name (string.ofString "x"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/scaled.ll") 2 7 2 26))]), (((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D2 Decimal.uint.Nil)))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/scaled.ll") 3 2 3 31))]), (((IId (Name (string.ofString "w"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 32) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D4 (Decimal.uint.D6 (Decimal.uint.D1 (Decimal.uint.D1 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D6 (Decimal.uint.D0 (Decimal.uint.D1 (Decimal.uint.D8 (Decimal.uint.D4 (Decimal.uint.D2 (Decimal.uint.D7 (Decimal.uint.D3 (Decimal.uint.D8 (Decimal.uint.D7 (Decimal.uint.D9 (Decimal.uint.D0 (Decimal.uint.D4 Decimal.uint.Nil)))))))))))))))))))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/scaled.ll") 4 7 4 58))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "w"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/scaled.ll") 5 7 5 32))])] (((IVoid 1), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/scaled.ll") 6 2 6 12))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0045_b : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0045_b)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "x")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/scaled.ll",
                                  start_line := 2, start_col := 7, end_line := 2, end_col := 26 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D4)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/scaled.ll",
                                  start_line := 3, start_col := 2, end_line := 3, end_col := 31 }]),
                          ((IId (Name (string.ofString "w")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 32))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer
                                        (Number.IntDecimal
                                          (Decimal.Neg
                                            Decimal.Nil.D4.D0.D9.D7.D8.D3.D7.D2.D4.D8.D1.D0.D6.D8.D6.D1.D1.D6.D4)))])),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/scaled.ll",
                                  start_line := 4, start_col := 7, end_line := 4, end_col := 58 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "w"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/scaled.ll",
                                  start_line := 5, start_col := 7, end_line := 5, end_col := 32 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0045/scaled.ll",
                                start_line := 6, start_col := 2, end_line := 6, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0045_b, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0045 `scaled.ll`, Vellvm side**: one `getelementptr i32` by `-2^62` (the same `-2^64` bytes), then `load i32`; UB. -/
theorem obs_D0045_b : ObsV (interpreter [string.ofString "todo"] D0045_b) (.fin {} .ub) := by
  vstep [conv_D0045_b]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

/-- `back.v.ast`. -/
def D0045_back : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IId (Name (string.ofString "x"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 2 7 2 26))]), (((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D2 Decimal.uint.Nil)))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 3 2 3 31))]), (((IId (Name (string.ofString "w1"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D9 (Decimal.uint.D2 (Decimal.uint.D2 (Decimal.uint.D3 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D2 (Decimal.uint.D0 (Decimal.uint.D3 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D5 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D7 (Decimal.uint.D5 (Decimal.uint.D8 (Decimal.uint.D0 (Decimal.uint.D8 Decimal.uint.Nil)))))))))))))))))))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 4 8 4 58))]), (((IId (Name (string.ofString "w"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "w1")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D9 (Decimal.uint.D2 (Decimal.uint.D2 (Decimal.uint.D3 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D2 (Decimal.uint.D0 (Decimal.uint.D3 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D5 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D7 (Decimal.uint.D5 (Decimal.uint.D8 (Decimal.uint.D0 (Decimal.uint.D7 Decimal.uint.Nil)))))))))))))))))))))))]))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 5 7 5 57))]), (((IId (Name (string.ofString "w2"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "w")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 6 8 6 39))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "w2"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 7 7 7 33))])] (((IVoid 1), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "fixtures/d0045/back.ll") 8 2 8 12))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0045_back : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0045_back)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "x")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/back.ll",
                                  start_line := 2, start_col := 7, end_line := 2, end_col := 26 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D4)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/back.ll",
                                  start_line := 3, start_col := 2, end_line := 3, end_col := 31 }]),
                          ((IId (Name (string.ofString "w1")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer
                                        (Number.IntDecimal
                                          (Decimal.Neg
                                            Decimal.Nil.D8.D0.D8.D5.D7.D7.D4.D5.D8.D6.D3.D0.D2.D7.D3.D3.D2.D2.D9)))])),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/back.ll",
                                  start_line := 4, start_col := 8, end_line := 4, end_col := 58 }]),
                          ((IId (Name (string.ofString "w")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "w1"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer
                                        (Number.IntDecimal
                                          (Decimal.Pos
                                            Decimal.Nil.D7.D0.D8.D5.D7.D7.D4.D5.D8.D6.D3.D0.D2.D7.D3.D3.D2.D2.D9)))])),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/back.ll",
                                  start_line := 5, start_col := 7, end_line := 5, end_col := 57 }]),
                          ((IId (Name (string.ofString "w2")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "w"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/back.ll",
                                  start_line := 6, start_col := 8, end_line := 6, end_col := 39 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "w2"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "fixtures/d0045/back.ll",
                                  start_line := 7, start_col := 7, end_line := 7, end_col := 33 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "fixtures/d0045/back.ll",
                                start_line := 8, start_col := 2, end_line := 8, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0045_back, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0045 control `back.ll`, Vellvm side**: `-2^63`, `+2^63-1`, `+1`, then `load i32`: back at `%x`; `i32 42`, as LLVM2Lean. -/
theorem obs_D0045_back : ObsV (interpreter [string.ofString "todo"] D0045_back) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  vstep [conv_D0045_back]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0045
