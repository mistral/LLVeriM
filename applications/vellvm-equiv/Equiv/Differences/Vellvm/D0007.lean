import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0007

`differences/D-0007.ll`: an `inbounds` GEP out of an `alloca [2 x i32]` and back is not poison in Vellvm, so the store and load through it succeed and the program returns 3. `D0007` is `differences/D-0007.ll` (from
`vellvm -print-ast` 7f0610c, with its source positions), translated mechanically from Rocq term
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

namespace Equiv.Differences.Vellvm.D0007
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0007.ll`. -/
def D0007 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_Array (2) ((TYPE_I 32))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0007.ll") (2) (7) (2) (23)))]), (((IId (Name (string.ofString "q"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) (TYPE_I 32) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D5 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0007.ll") (3) (7) (3) (48)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) (TYPE_I 32) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D5 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0007.ll") (4) (7) (4) (49)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "r"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0007.ll") (5) (2) (5) (21)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "r"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0007.ll") (6) (7) (6) (23)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0007.ll") (7) (2) (7) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0007 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0007)) =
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Alloca (DTYPE_Array false 2 (DTYPE_Base (DTYPE_I 32))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0007.ll", start_line := 2,
                                  start_col := 7, end_line := 2, end_col := 23 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := true, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 32))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0007.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 48 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := true, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 32))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Neg Decimal.Nil.D5)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0007.ll", start_line := 4,
                                  start_col := 7, end_line := 4, end_col := 49 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "r")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0007.ll", start_line := 5,
                                  start_col := 2, end_line := 5, end_col := 21 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "r")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0007.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0007.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0007, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0007, Vellvm side**: an `inbounds` GEP out of an `alloca [2 x i32]` and back is not poison in Vellvm, so the store and load through it succeed and the program returns 3. -/
theorem obs_D0007 : ObsV (interpreter [string.ofString "todo"] D0007) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  vstep [conv_D0007]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0007

