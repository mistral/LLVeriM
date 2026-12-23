import Equiv.Sim.VExamples
import Equiv.Sim.VLoad
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
/-!
# The Vellvm side of D-0025

`differences/D-0025.ll`: `main` calls `mem_read_writes_global`, declared `memory(read)`, which stores `i32 1` to `@g`; `main`
then loads `@g`. Vellvm ignores the `memory` attribute, so the run ends with `i32 1`. LLVM2Lean's
side is in the entry.
`D0025` is `differences/D-0025.ll` (from `vellvm -print-ast`), with its source positions.
`obs_D0025` is the observation of `TopLevel.interpreter` on it, the value in
`differences/D-0025.ll`. The proof is symbolic execution by `vload` (`Equiv.Sim.VLoad`).
-/

namespace Equiv.Sim.Examples.D0025
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0025 : ll_toplevel_entities :=
[(TLE_Global (mk_global (Name (string.ofString "g")) (TYPE_I 32) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))) false false [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "mem_read_writes_global")) (TYPE_Function (TYPE_Void)
        [] false) ([], []) [(FNATTR_Memory [(LOC_Default, ACC_Read)])] []) [] ((mk_block (Anon 0) [] [(((IVoid 0), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0025.ll") 6 2 6 21))])] (((IVoid 1), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0025.ll") 7 2 7 10))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IVoid 0), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "mem_read_writes_global"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0025.ll") 10 20 11 37))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0025.ll") 12 7 12 23))])] (((IVoid 1), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0025.ll") 13 2 13 12))]) none), [])))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0025 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0025)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
      m_globals :=
        [{ g_ident := Name (string.ofString "g"), g_typ := DTYPE_Base (DTYPE_I 32), g_constant := false,
            g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
            g_externally_initialized := false, g_alias := false, g_annotations := [] }],
      m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "mem_read_writes_global"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [FNATTR_Memory [(LOC_Default, ACC_Read)]],
                dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0025.ll", start_line := 6,
                                  start_col := 2, end_line := 6, end_col := 21 }])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0025.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 10 }]),
                      blk_comments := none }],
                args := [] } },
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
                        [((IVoid 0,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "mem_read_writes_global"))))
                                [] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0025.ll", start_line := 10,
                                  start_col := 20, end_line := 11, end_col := 37 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0025.ll", start_line := 12,
                                  start_col := 7, end_line := 12, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0025.ll", start_line := 13,
                                start_col := 2, end_line := 13, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0025, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem obs_D0025 : ObsV (interpreter [] D0025) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  vload [conv_D0025, vgepI, vgepH, allocate_global, initialize_global, g_alias, g_typ, g_ident, g_exp]
  simp only [ObsV_Tau, ObsV_Ret, and_true, and_self]

end Equiv.Sim.Examples.D0025
