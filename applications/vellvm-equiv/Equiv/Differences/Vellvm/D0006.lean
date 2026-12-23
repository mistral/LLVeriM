import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0006

`differences/D-0006.ll`: `getelementptr {i8, i128}, ptr null, 0, 1` is 8 in Vellvm (its `i128` alignment is 8, ignoring the module's datalayout), so the program returns 8. `D0006` is `differences/D-0006.ll` (from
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

namespace Equiv.Differences.Vellvm.D0006
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0006.ll`. -/
def D0006 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "g"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_Struct [(TYPE_I 8), (TYPE_I 128)]) (((TYPE_Pointer none), EXP_Null)) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0006.ll") (5) (7) (5) (55)))]), (((IId (Name (string.ofString "x"))), (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "g")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0006.ll") (6) (7) (6) (29)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Trunc false false)) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "x")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0006.ll") (7) (7) (7) (26)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0006.ll") (8) (2) (8) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0006 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0006)) =
    { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "g")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Struct false [DTYPE_Base (DTYPE_I 8), DTYPE_Base (DTYPE_I 128)])
                                  (DTYPE_Base DTYPE_Pointer, EXP_Null)
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                    (DTYPE_Base (DTYPE_I 32),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0006.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 55 }]),
                          ((IId (Name (string.ofString "x")),
                              INSTR_Op
                                (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "g")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0006.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 29 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Trunc false false)) (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "x")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0006.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 26 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0006.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0006, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, Vellvm.Utils.ListUtil.map_In, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0006, Vellvm side**: `getelementptr {i8, i128}, ptr null, 0, 1` is 8 in Vellvm (its `i128` alignment is 8, ignoring the module's datalayout), so the program returns 8. -/
theorem obs_D0006 : ObsV (interpreter [string.ofString "todo"] D0006) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))) := by
  vstep [conv_D0006]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0006

