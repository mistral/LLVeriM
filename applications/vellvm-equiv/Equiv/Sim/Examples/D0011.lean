import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0011

`differences/D-0011.ll`: `fadd double` of the signalling NaN `0x7FF0000000000001` and `3.14`,
compared bitwise with the input. Vellvm keeps the first NaN operand (`binop_nan_pl64`), so the
program returns 1. `D0011` is `differences/D-0011.v.ast` (from `vellvm -print-ast`), with its
source positions. The proof is symbolic execution by `vstep`: no kernel evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Sim.Examples.D0011
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0011.v.ast`. -/
def D0011 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({
       blk_id := raw_id.Anon 0, blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "d"), instr.INSTR_Op (exp.OP_FBinop fbinop.FAdd [] (typ.TYPE_FP FP_double)
            (exp.EXP_Float (FS_hex FH_X (Hexadecimal.uint.D7 (Hexadecimal.uint.Df (Hexadecimal.uint.Df (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D0 (Hexadecimal.uint.D1 Hexadecimal.uint.Nil))))))))))))))))))
            (exp.EXP_Float (FS_decimal (Decimal.decimal.Decimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil)) (Decimal.uint.D1 (Decimal.uint.D4 Decimal.uint.Nil))))))),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 2, start_col := 7, end_line := 2, end_col := 43 }]),
        ((instr_id.IId (nm "b"), instr.INSTR_Op (exp.OP_Conversion CONV_Bitcast (typ.TYPE_FP FP_double)
            (loc "d") (typ.TYPE_I 64))),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 3, start_col := 7, end_line := 3, end_col := 31 }]),
        ((instr_id.IId (nm "c"), instr.INSTR_Op (exp.OP_ICmp false icmp.Eq (typ.TYPE_I 64) (loc "b")
            (int (Decimal.uint.D9 (Decimal.uint.D2 (Decimal.uint.D1 (Decimal.uint.D8 (Decimal.uint.D8 (Decimal.uint.D6 (Decimal.uint.D8 (Decimal.uint.D4 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D2 (Decimal.uint.D2 (Decimal.uint.D7 (Decimal.uint.D4 (Decimal.uint.D0 (Decimal.uint.D5 (Decimal.uint.D3 (Decimal.uint.D1 (Decimal.uint.D3 Decimal.uint.Nil)))))))))))))))))))))),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 4, start_col := 7, end_line := 4, end_col := 42 }]),
        ((instr_id.IId (nm "r"), instr.INSTR_Op (exp.OP_Conversion (CONV_Pure (Zext false)) (typ.TYPE_I 1)
            (loc "c") (typ.TYPE_I 32))),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 5, start_col := 7, end_line := 5, end_col := 24 }])],
       blk_term := ((instr_id.IVoid 0, terminator.TERM_Ret (typ.TYPE_I 32, loc "r")),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 6, start_col := 2, end_line := 6, end_col := 12 }]),
       blk_comments := none }, []) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0011 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0011)) =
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
                        [((IId (Name (string.ofString "d")),
                              INSTR_Op
                                (OP_FBinop FAdd [] (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Float
                                    (FS_hex FH_X Hexadecimal.Nil.D1.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.D0.Df.Df.D7))
                                  (EXP_Float
                                    (FS_decimal
                                      (Decimal.decimal.Decimal (Decimal.Pos Decimal.Nil.D3) Decimal.Nil.D4.D1))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 2,
                                  start_col := 7, end_line := 2, end_col := 43 }]),
                          ((IId (Name (string.ofString "b")),
                              INSTR_Op
                                (OP_Conversion CONV_Bitcast (DTYPE_Base (DTYPE_FP FP_double))
                                  (EXP_Ident (ID_Local (Name (string.ofString "d")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 31 }]),
                          ((IId (Name (string.ofString "c")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "b"))))
                                  (EXP_Integer
                                    (Number.IntDecimal
                                      (Decimal.Pos
                                        Decimal.Nil.D3.D1.D3.D5.D0.D4.D7.D2.D2.D7.D3.D4.D8.D6.D8.D8.D1.D2.D9))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 4,
                                  start_col := 7, end_line := 4, end_col := 42 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "c")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 24 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0011.ll", start_line := 6,
                                start_col := 2, end_line := 6, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0011, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0011, Vellvm side**: Vellvm's run of `differences/D-0011.ll` returns `i32 1`. -/
theorem obs_D0011 : ObsV (interpreter [] D0011) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0011]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0011
