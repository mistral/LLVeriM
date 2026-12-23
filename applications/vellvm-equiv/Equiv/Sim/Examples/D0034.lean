import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0034

`differences/D-0034.ll`: `fcmp ninf ueq float 0x47EFFFFFE0000000, 0xFFF0000000000000`, then a
`br` on the result. Vellvm ignores the fast-math flag `ninf` (Denotation.lean:311-325), so the
comparison is `false` and `main` returns `i32 0`; under LangRef c46feed:4474-4477 the result is
poison and the `br` is UB. `D0034` is `differences/D-0034.ll` (from `vellvm -print-ast`, mechanically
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
namespace Equiv.Sim.Examples.D0034
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0034.ll`. -/
def D0034 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "c"))), (INSTR_Op (OP_FCmp FUeq [Ninf] (TYPE_FP FP_float) (EXP_Float (FS_hex FH_X (Hexadecimal.D4 (Hexadecimal.D7 (Hexadecimal.De (Hexadecimal.Df (Hexadecimal.Df (Hexadecimal.Df (Hexadecimal.Df (Hexadecimal.Df (Hexadecimal.De (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 Hexadecimal.Nil)))))))))))))))))) (EXP_Float (FS_hex FH_X (Hexadecimal.Df (Hexadecimal.Df (Hexadecimal.Df (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 (Hexadecimal.D0 Hexadecimal.Nil))))))))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0034.ll") (9) (7) (9) (65)))])] (((IVoid (0)), (TERM_Br ((TYPE_I 1), (EXP_Ident (ID_Local (Name (string.ofString "c"))))) (Name (string.ofString "yes")) (Name (string.ofString "no")))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0034.ll") (10) (2) (10) (33)))]) none), [(mk_block (Name (string.ofString "yes")) [] [] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0034.ll") (12) (2) (12) (11)))]) none), (mk_block (Name (string.ofString "no")) [] [] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0034.ll") (14) (2) (14) (11)))]) none)])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0034 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0034)) =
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
                        [((IId (Name (string.ofString "c")),
                              INSTR_Op
                                (OP_FCmp FUeq [Ninf] (DTYPE_Base (DTYPE_FP FP_float))
                                  (EXP_Float
                                    (FS_hex FH_X Hexadecimal.Nil.D0.D0.D0.D0.D0.D0.D0.De.Df.Df.Df.Df.Df.De.D7.D4))
                                  (EXP_Float
                                    (FS_hex FH_X Hexadecimal.Nil.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.Df.Df.Df)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0034.ll", start_line := 9,
                                  start_col := 7, end_line := 9, end_col := 65 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "c"))))
                              (Name (string.ofString "yes")) (Name (string.ofString "no"))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0034.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 33 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "yes"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0034.ll", start_line := 12,
                                start_col := 2, end_line := 12, end_col := 11 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "no"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0034.ll", start_line := 14,
                                start_col := 2, end_line := 14, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0034, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
/-- **D-0034, Vellvm side**: Vellvm's run of `differences/D-0034.ll` returns `i32 0`. -/
theorem obs_D0034 : ObsV (interpreter [] D0034) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0034]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0034
