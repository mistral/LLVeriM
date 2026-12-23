import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0021

`differences/D-0021.ll`: `tail call` hands the caller's alloca to `@g`; Vellvm ignores the
`tail` marker (it has no frame-access rule for it), so `@g` loads 42 and the program returns 42.
`D0021` is `differences/D-0021.v.ast` (from `vellvm -print-ast`, with its source
positions), translated mechanically from Rocq term syntax. The proof is symbolic execution by
`vstep` (`Equiv/Sim/VTactic.lean`): no kernel evaluation of the tree. argv is `["todo"]`, as in the
recorded `D-0021.vellvm-i.json`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0021
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0021.v.ast`. -/
def D0021 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "g")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_Pointer none)] false) ([], [[]]) [FNATTR_Noinline] []) [(Name (string.ofString "p"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0021.ll") (7) (7) (7) (23)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0021.ll") (8) (2) (8) (12)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0021.ll") (11) (7) (11) (17)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 (Decimal.D2 Decimal.Nil)))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0021.ll") (12) (2) (12) (22)))]), (((IId (Name (string.ofString "r"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))), [])] [ANN_tail tailcall.Tail] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0021.ll") (13) (7) (13) (31)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0021.ll") (14) (2) (14) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0021 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0021)) = 
  { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "g"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[]]), dc_attrs := [FNATTR_Noinline], dc_annotations := [] },
            df_args := [Name (string.ofString "p")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0021.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0021.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 12 }]),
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
                                { filename := string.ofString "equiv/differences/D-0021.ll", start_line := 11,
                                  start_col := 7, end_line := 11, end_col := 17 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D4)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0021.ll", start_line := 12,
                                  start_col := 2, end_line := 12, end_col := 22 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "g"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))), [])]
                                [ANN_tail Tail] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0021.ll", start_line := 13,
                                  start_col := 7, end_line := 13, end_col := 31 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0021.ll", start_line := 14,
                                start_col := 2, end_line := 14, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0021, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0021, Vellvm side**: the program returns 42. -/
theorem obs_D0021 : ObsV (interpreter [string.ofString "todo"] D0021) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  vstep [conv_D0021]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0021
