import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0040

D-0040 (contract fusion). `differences/D-0040.ll` is the witness:
`fmul contract` then `fadd contract` on doubles with a = b = 1 + 2^-27 and c = -(1 + 2^-26).
Unfused, a*b = 1 + 2^-26 + 2^-54 rounds to 1 + 2^-26, so the sum is 0 and `main` returns 1
(`fcmp oeq` with 0). Fused into one rounding (fma), the sum is 2^-54 and `main` returns 0.

Vellvm's `fmul` and `fadd` ignore the `contract` flag and round each operation separately (`Denotation.lean:312`,
`OP_FBinop fop _ dt op1 op2`, drops the fast-math flags before `eval_fop`), so `main` returns `i32 1`, as
the recorded `vellvm -i` run does (`D-0040.vellvm-i.json`). `D0040` is `differences/D-0040.ll`
(`vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`); the two float
operations and the comparison are evaluated by `veval`, which the kernel re-checks.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0040
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0040.ll`. -/
def D0040 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "m"))), (INSTR_Op (OP_FBinop FMul [Contract] (TYPE_FP FP_double) (EXP_Float (FS_hex FH_X (Hexadecimal.uint.D3 (Hexadecimal.uint.Df (Hexadecimal.uint.Df (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D2 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 Hexadecimal.uint.Nil)))))))))))))))))) (EXP_Float (FS_hex FH_X (Hexadecimal.uint.D3 (Hexadecimal.uint.Df (Hexadecimal.uint.Df (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D2 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 Hexadecimal.uint.Nil))))))))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0040.ll") (6) (7) (6) (66)))]), (((IId (Name (string.ofString "s"))), (INSTR_Op (OP_FBinop FAdd [Contract] (TYPE_FP FP_double) (EXP_Ident (ID_Local (Name (string.ofString "m")))) (EXP_Float (FS_hex FH_X (Hexadecimal.uint.Db (Hexadecimal.uint.Df (Hexadecimal.uint.Df (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D4 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 Hexadecimal.uint.Nil))))))))))))))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0040.ll") (7) (7) (7) (50)))]), (((IId (Name (string.ofString "z"))), (INSTR_Op (OP_FCmp FOeq [] (TYPE_FP FP_double) (EXP_Ident (ID_Local (Name (string.ofString "s")))) (EXP_Float (FS_decimal (Decimal.decimal.DecimalExp (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)) (Decimal.uint.D0 (Decimal.uint.D0 (Decimal.uint.D0 (Decimal.uint.D0 (Decimal.uint.D0 (Decimal.uint.D0 Decimal.uint.Nil)))))) (Decimal.signed_int.Pos (Decimal.uint.D0 (Decimal.uint.D0 Decimal.uint.Nil))))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0040.ll") (8) (7) (8) (39)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "z")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0040.ll") (9) (7) (9) (24)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0040.ll") (10) (2) (10) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0040 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0040)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "m")),
                              INSTR_Op
                                (OP_FBinop FMul [Contract] (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Float
                                    (FS_hex FH_X Hexadecimal.Nil.D0.D0.D0.D0.D0.D0.D2.D0.D0.D0.D0.D0.D0.Df.Df.D3))
                                  (EXP_Float
                                    (FS_hex FH_X Hexadecimal.Nil.D0.D0.D0.D0.D0.D0.D2.D0.D0.D0.D0.D0.D0.Df.Df.D3)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0040.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 66 }]),
                          ((IId (Name (string.ofString "s")),
                              INSTR_Op
                                (OP_FBinop FAdd [Contract] (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Ident (ID_Local (Name (string.ofString "m"))))
                                  (EXP_Float
                                    (FS_hex FH_X Hexadecimal.Nil.D0.D0.D0.D0.D0.D0.D4.D0.D0.D0.D0.D0.D0.Df.Df.Db)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0040.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 50 }]),
                          ((IId (Name (string.ofString "z")),
                              INSTR_Op
                                (OP_FCmp FOeq [] (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Ident (ID_Local (Name (string.ofString "s"))))
                                  (EXP_Float
                                    (FS_decimal
                                      (Decimal.decimal.DecimalExp (Decimal.Pos Decimal.Nil.D0)
                                        Decimal.Nil.D0.D0.D0.D0.D0.D0 (Decimal.Pos Decimal.Nil.D0.D0)))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0040.ll", start_line := 8,
                                  start_col := 7, end_line := 8, end_col := 39 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "z")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0040.ll", start_line := 9,
                                  start_col := 7, end_line := 9, end_col := 24 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0040.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0040, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, Vellvm.Utils.ListUtil.map_In, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0040, Vellvm side**: no fusion; `main` returns `i32 1` (argv `["todo"]`, as the drivers and
`vellvm -i`). -/
theorem obs_D0040 : ObsV (interpreter [string.ofString "todo"] D0040) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0040]
  simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0040

