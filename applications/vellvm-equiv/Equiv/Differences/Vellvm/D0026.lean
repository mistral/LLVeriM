import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0026

`differences/D-0026.ll`: `alloca i24, i32 2` allocates 2 × 3 bytes (the store size) in Vellvm, while the GEP to element 1 strides by 4 (the alloc size), so the `i24` store at offset 4 leaves the block: UB. `D0026` is `differences/D-0026.ll` (from
`vellvm -print-ast` 7f0610c, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.

The global case, D-0026-b (`differences/D-0026-b.ll`): `@g = global i24 0`
gets 3 bytes (`allocate_global` is `alloca (g_typ g) 1`), so `store i8 7` at byte 3 is outside the
block: UB, proved the same way below as `obs_D0026_b`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0026
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0026.ll`. -/
def D0026 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 24) [ANN_num_elements ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)))))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026.ll") (2) (7) (2) (24)))]), (((IId (Name (string.ofString "q"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 24) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026.ll") (3) (7) (3) (39)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 24), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026.ll") (4) (2) (4) (21)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 24) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026.ll") (5) (7) (5) (23)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 24) (EXP_Ident (ID_Local (Name (string.ofString "v")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026.ll") (6) (7) (6) (25)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026.ll") (7) (2) (7) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0026 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0026)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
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
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 24))
                                [ANN_num_elements
                                    (DTYPE_Base (DTYPE_I 32),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026.ll", start_line := 2,
                                  start_col := 7, end_line := 2, end_col := 24 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 24))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 39 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 24), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026.ll", start_line := 4,
                                  start_col := 2, end_line := 4, end_col := 21 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 24))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 23 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 24))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0026.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0026, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0026, Vellvm side**: `alloca i24, i32 2` allocates 2 × 3 bytes (the store size) in Vellvm, while the GEP to element 1 strides by 4 (the alloc size), so the `i24` store at offset 4 leaves the block: UB. -/
theorem obs_D0026 : ObsV (interpreter [string.ofString "todo"] D0026) (.fin {} .ub) := by
  vstep [conv_D0026]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

/-- `differences/D-0026-b.ll`. -/
def D0026_b : ll_toplevel_entities :=
 [(TLE_Global (mk_global (Name (string.ofString "g")) (TYPE_I 24) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))) false false [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026-b.ll") (4) (7) (4) (38)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026-b.ll") (5) (2) (5) (20)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 8) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026-b.ll") (6) (7) (6) (22)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 8) (EXP_Ident (ID_Local (Name (string.ofString "v")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026-b.ll") (7) (7) (7) (24)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0026-b.ll") (8) (2) (8) (12)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0026_b : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0026_b)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
      m_globals :=
        [{ g_ident := Name (string.ofString "g"), g_typ := DTYPE_Base (DTYPE_I 24), g_constant := false,
            g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026-b.ll", start_line := 4,
                                  start_col := 7, end_line := 4, end_col := 38 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026-b.ll", start_line := 5,
                                  start_col := 2, end_line := 5, end_col := 20 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 8))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026-b.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 22 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 8))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0026-b.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 24 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0026-b.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0026_b, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0026-b, Vellvm side**: (b) a store to byte 3 of `global i24`, outside its 3-byte block: UB. -/
theorem obs_D0026_b : ObsV (interpreter [string.ofString "todo"] D0026_b) (.fin {} .ub) := by
  vstep [conv_D0026_b]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0026

