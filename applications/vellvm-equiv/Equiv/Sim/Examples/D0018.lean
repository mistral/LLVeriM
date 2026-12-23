import Equiv.Sim.VExamples
import Equiv.Sim.VLoad
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
/-!
# The Vellvm side of D-0018

`differences/D-0018.ll`: `main` calls `f(a, a)`: `f` stores `i32 1` through `p` (`!tbaa` int), `i16 9` through `q` (`!tbaa`
short), then loads `i32` through `p`. Vellvm ignores `!tbaa`, so the run ends with `i32 9`. LLVM2Lean's side is
in the entry.
`D0018` is `differences/D-0018.ll` (from `vellvm -print-ast`), with its source positions.
`obs_D0018` is the observation of `TopLevel.interpreter` on it, the value in
`differences/D-0018.ll`. The proof is symbolic execution by `vload` (`Equiv.Sim.VLoad`).
-/

namespace Equiv.Sim.Examples.D0018
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0018 : ll_toplevel_entities :=
[(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "f")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_Pointer none), (TYPE_Pointer none)] false) ([], [[], []]) [FNATTR_Noinline] []) [(Name (string.ofString "p")), (Name (string.ofString "q"))] ((mk_block (Anon 0) [] [(((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 6 2 6 40)), (METADATA_Pair (METADATA_Id (Name (string.ofString "tbaa"))) (METADATA_Id (Anon 5)))]), (((IVoid 1), (INSTR_Store ((TYPE_I 16), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D9 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 7 2 7 40)), (METADATA_Pair (METADATA_Id (Name (string.ofString "tbaa"))) (METADATA_Id (Anon 8)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 8 7 8 42)), (METADATA_Pair (METADATA_Id (Name (string.ofString "tbaa"))) (METADATA_Id (Anon 5)))])] (((IVoid 2), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 9 2 9 12))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 12 7 12 26))]), (((IId (Name (string.ofString "r"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "f"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))), []), (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 13 6 13 34))])] (((IVoid 0), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0018.ll") 14 2 14 12))]) none), []))),(TLE_Metadata (METADATA_Id (Anon 3)) false (METADATA_Node [(METADATA_Id (Name (string.ofString "\"omnipotent char\""))), (METADATA_Id (Anon 4)), (METADATA_Const ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 4)) false (METADATA_Node [(METADATA_Id (Name (string.ofString "\"Simple C/C++ TBAA\"")))])),(TLE_Metadata (METADATA_Id (Anon 5)) false (METADATA_Node [(METADATA_Id (Anon 6)), (METADATA_Id (Anon 6)), (METADATA_Const ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 6)) false (METADATA_Node [(METADATA_Id (Name (string.ofString "\"int\""))), (METADATA_Id (Anon 3)), (METADATA_Const ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 7)) false (METADATA_Node [(METADATA_Id (Name (string.ofString "\"short\""))), (METADATA_Id (Anon 3)), (METADATA_Const ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))])),(TLE_Metadata (METADATA_Id (Anon 8)) false (METADATA_Node [(METADATA_Id (Anon 7)), (METADATA_Id (Anon 7)), (METADATA_Const ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))]))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0018 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0018)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "f"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[], []]), dc_attrs := [FNATTR_Noinline], dc_annotations := [] },
            df_args := [Name (string.ofString "p"), Name (string.ofString "q")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 6,
                                  start_col := 2, end_line := 6, end_col := 40 },
                              (METADATA_Id (Name (string.ofString "tbaa"))).METADATA_Pair (METADATA_Id (Anon 5))]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 16), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 7,
                                  start_col := 2, end_line := 7, end_col := 40 },
                              (METADATA_Id (Name (string.ofString "tbaa"))).METADATA_Pair (METADATA_Id (Anon 8))]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 8,
                                  start_col := 7, end_line := 8, end_col := 42 },
                              (METADATA_Id (Name (string.ofString "tbaa"))).METADATA_Pair (METADATA_Id (Anon 5))])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "p"), Name (string.ofString "q")] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "a")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 12,
                                  start_col := 7, end_line := 12, end_col := 26 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "f"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))), []),
                                  ((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))), [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 13,
                                  start_col := 6, end_line := 13, end_col := 34 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0018.ll", start_line := 14,
                                start_col := 2, end_line := 14, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0018, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
set_option pp.proofs false in
theorem obs_D0018 : ObsV (interpreter [] D0018) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 9)))) := by
  vload [conv_D0018]
  simp only [ObsV_Tau, ObsV_Ret, and_true, and_self]

end Equiv.Sim.Examples.D0018
