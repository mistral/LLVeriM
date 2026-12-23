import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0029

`differences/D-0029.ll`: the callee stores `i32 1` through its `ptr readonly` argument.
Vellvm ignores `readonly` (syntax only), so `main` reads back and returns `i32 1`. `D0029` is `differences/D-0029.ll` (from `vellvm -print-ast`, mechanically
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
namespace Equiv.Sim.Examples.D0029
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0029.ll`. -/
def D0029 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "readonly_writes")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[PARAMATTR_Readonly]]) [] []) [(Name (string.ofString "p"))] ((mk_block (Anon (0)) [] [(((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (4) (2) (4) (21)))])] (((IVoid (1)), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (5) (2) (5) (10)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (9) (7) (9) (17)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (10) (2) (10) (21)))]), (((IVoid (1)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "readonly_writes"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (10) (21) (11) (36)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (12) (7) (12) (23)))])] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0029.ll") (13) (2) (13) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0029 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0029)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "readonly_writes"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[PARAMATTR_Readonly]]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "p")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 4,
                                  start_col := 2, end_line := 4, end_col := 21 }])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 5,
                                start_col := 2, end_line := 5, end_col := 10 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "p")] } },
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
                        [((IId (Name (string.ofString "a")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 9,
                                  start_col := 7, end_line := 9, end_col := 17 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 10,
                                  start_col := 2, end_line := 10, end_col := 21 }]),
                          ((IVoid 1,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "readonly_writes"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 10,
                                  start_col := 21, end_line := 11, end_col := 36 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 12,
                                  start_col := 7, end_line := 12, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0029.ll", start_line := 13,
                                start_col := 2, end_line := 13, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0029, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0029, Vellvm side**: Vellvm's run of `differences/D-0029.ll` returns `DVALUE_I 32 (Integers.repr 32 1)`. -/
theorem obs_D0029 : ObsV (interpreter [] D0029) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vstep [conv_D0029]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0029
