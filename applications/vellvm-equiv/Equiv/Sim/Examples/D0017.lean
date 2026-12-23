import Equiv.Sim.VExamples
import Equiv.Sim.VLoad
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
/-!
# The Vellvm side of D-0017

`differences/D-0017.ll`: `main` stores 3 in an `i32` and calls `accum(x, x)`, whose two parameters are `noalias`: `accum`
adds `*src` to `*dst` twice. Vellvm ignores `noalias`, so the run ends with `i32 12`. LLVM2Lean's side
is in the entry.
`D0017` is `differences/D-0017.ll` (from `vellvm -print-ast`), with its source positions.
`obs_D0017` is the observation of `TopLevel.interpreter` on it, the value in
`differences/D-0017.ll`. The proof is symbolic execution by `vload` (`Equiv.Sim.VLoad`).
-/

namespace Equiv.Sim.Examples.D0017
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0017 : ll_toplevel_entities :=
[(TLE_Source_filename (string.ofString "src/restrict_alias.c")),(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "accum")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none), (TYPE_Pointer none)] false) ([], [[PARAMATTR_Noalias, PARAMATTR_Noundef], [PARAMATTR_Noalias, PARAMATTR_Noundef]]) [(FNATTR_Attr_grp 0)] [ANN_preemption_specifier PREEMPTION_Dso_local]) [(Name (string.ofString "dst")), (Name (string.ofString "src"))] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Anon 0)), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "src"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 9 7 9 34))]), (((IId (Anon 1)), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "dst"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 10 7 10 34))]), (((IId (Name (string.ofString "add"))), (INSTR_Op (OP_IBinop (ibinop.Add false true) (TYPE_I 32) (EXP_Ident (ID_Local (Anon 1))) (EXP_Ident (ID_Local (Anon 0)))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 11 9 11 27))]), (((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "add"))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "dst"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 12 2 12 35))]), (((IId (Anon 2)), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "src"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 13 7 13 34))]), (((IId (Anon 3)), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "dst"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 14 7 14 34))]), (((IId (Name (string.ofString "add1"))), (INSTR_Op (OP_IBinop (ibinop.Add false true) (TYPE_I 32) (EXP_Ident (ID_Local (Anon 3))) (EXP_Ident (ID_Local (Anon 2)))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 15 10 15 28))]), (((IVoid 1), (INSTR_Store ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "add1"))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "dst"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 16 2 16 36))])] (((IVoid 2), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 17 2 17 10))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [(FNATTR_Attr_grp 0)] [ANN_preemption_specifier PREEMPTION_Dso_local]) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "x"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 23 7 23 26))]), (((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 24 2 24 30))]), (((IVoid 1), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "accum"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))), [PARAMATTR_Noundef]), (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))), [PARAMATTR_Noundef])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 24 30 25 50))]), (((IId (Anon 0)), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "x"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 26 7 26 32))])] (((IVoid 2), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Anon 0)))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0017.ll") 27 2 27 12))]) none), []))),(TLE_Attribute_group 0 [FNATTR_Noinline, FNATTR_Nounwind, FNATTR_Uwtable none, (FNATTR_Key_value ((string.ofString "frame-pointer"), (string.ofString "all"))), (FNATTR_Key_value ((string.ofString "min-legal-vector-width"), (string.ofString "0"))), (FNATTR_Key_value ((string.ofString "no-trapping-math"), (string.ofString "true"))), (FNATTR_Key_value ((string.ofString "stack-protector-buffer-size"), (string.ofString "8"))), (FNATTR_Key_value ((string.ofString "target-cpu"), (string.ofString "x86-64"))), (FNATTR_Key_value ((string.ofString "target-features"), (string.ofString "+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87"))), (FNATTR_Key_value ((string.ofString "tune-cpu"), (string.ofString "generic")))]),(TLE_Metadata (METADATA_Id (Name (string.ofString "llvm.module.flags"))) false (METADATA_Node [(METADATA_Id (Anon 0)), (METADATA_Id (Anon 1)), (METADATA_Id (Anon 2)), (METADATA_Id (Anon 3))])),(TLE_Metadata (METADATA_Id (Name (string.ofString "llvm.ident"))) false (METADATA_Node [(METADATA_Id (Anon 4))])),(TLE_Metadata (METADATA_Id (Anon 0)) false (METADATA_Node [(METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil)))))), (METADATA_Id (Name (string.ofString "\"PIC Level\""))), (METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 1)) false (METADATA_Node [(METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil)))))), (METADATA_Id (Name (string.ofString "\"PIE Level\""))), (METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 2)) false (METADATA_Node [(METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil)))))), (METADATA_Id (Name (string.ofString "\"uwtable\""))), (METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 3)) false (METADATA_Node [(METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil)))))), (METADATA_Id (Name (string.ofString "\"frame-pointer\""))), (METADATA_Const ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 4)) false (METADATA_Node [(METADATA_Id (Name (string.ofString "\"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)\"")))]))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0017 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0017)) =
    { m_name := some (string.ofString "src/restrict_alias.c"),
      m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "accum"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs :=
                  ([], [[PARAMATTR_Noalias, PARAMATTR_Noundef], [PARAMATTR_Noalias, PARAMATTR_Noundef]]),
                dc_attrs := [FNATTR_Attr_grp 0], dc_annotations := [ANN_preemption_specifier PREEMPTION_Dso_local] },
            df_args := [Name (string.ofString "dst"), Name (string.ofString "src")],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Anon 0),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "src"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 9,
                                  start_col := 7, end_line := 9, end_col := 34 }]),
                          ((IId (Anon 1),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "dst"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 10,
                                  start_col := 7, end_line := 10, end_col := 34 }]),
                          ((IId (Name (string.ofString "add")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Add false true) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Anon 1))) (EXP_Ident (ID_Local (Anon 0))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 11,
                                  start_col := 9, end_line := 11, end_col := 27 }]),
                          ((IVoid 0,
                              INSTR_Store (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "add"))))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "dst"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 12,
                                  start_col := 2, end_line := 12, end_col := 35 }]),
                          ((IId (Anon 2),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "src"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 13,
                                  start_col := 7, end_line := 13, end_col := 34 }]),
                          ((IId (Anon 3),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "dst"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 14,
                                  start_col := 7, end_line := 14, end_col := 34 }]),
                          ((IId (Name (string.ofString "add1")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Add false true) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Anon 3))) (EXP_Ident (ID_Local (Anon 2))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 15,
                                  start_col := 10, end_line := 15, end_col := 28 }]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "add1"))))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "dst"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 16,
                                  start_col := 2, end_line := 16, end_col := 36 }])],
                      blk_term :=
                        ((IVoid 2, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 17,
                                start_col := 2, end_line := 17, end_col := 10 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "dst"), Name (string.ofString "src")] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [FNATTR_Attr_grp 0],
                dc_annotations := [ANN_preemption_specifier PREEMPTION_Dso_local] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "x")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 23,
                                  start_col := 7, end_line := 23, end_col := 26 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 24,
                                  start_col := 2, end_line := 24, end_col := 30 }]),
                          ((IVoid 1,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "accum"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x")))),
                                    [PARAMATTR_Noundef]),
                                  ((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x")))),
                                    [PARAMATTR_Noundef])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 24,
                                  start_col := 30, end_line := 25, end_col := 50 }]),
                          ((IId (Anon 0),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 26,
                                  start_col := 7, end_line := 26, end_col := 32 }])],
                      blk_term :=
                        ((IVoid 2, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Anon 0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0017.ll", start_line := 27,
                                start_col := 2, end_line := 27, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0017, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
set_option pp.proofs false in
theorem obs_D0017 : ObsV (interpreter [] D0017) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 12)))) := by
  vload [conv_D0017, vgepI, vgepH, allocate_global, initialize_global, g_alias, g_typ, g_ident, g_exp]
  simp only [ObsV_Tau, ObsV_Ret, and_true, and_self]

end Equiv.Sim.Examples.D0017
