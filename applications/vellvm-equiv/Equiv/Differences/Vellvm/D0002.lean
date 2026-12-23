import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0002

`differences/D-0002.ll`: the global `@b` is declared `align 16`, but Vellvm drops the explicit alignment and places it at an address that is not a multiple of 16, so the `align 16` load is UB. `D0002` is `differences/D-0002.ll` (from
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

namespace Equiv.Differences.Vellvm.D0002
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0002.ll`. -/
def D0002 : ll_toplevel_entities :=
 [(TLE_Global (mk_global (Name (string.ofString "a")) (TYPE_I 8) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))) false false [])),(TLE_Global (mk_global (Name (string.ofString "b")) (TYPE_I 32) false (some (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))) false false [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "b"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0002.ll") (5) (7) (5) (33)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0002.ll") (6) (2) (6) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0002 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0002)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
      m_globals :=
        [{ g_ident := Name (string.ofString "a"), g_typ := DTYPE_Base (DTYPE_I 8), g_constant := false,
            g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))),
            g_externally_initialized := false, g_alias := false, g_annotations := [] },
          { g_ident := Name (string.ofString "b"), g_typ := DTYPE_Base (DTYPE_I 32), g_constant := false,
            g_exp := some (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))),
            g_externally_initialized := false, g_alias := false,
            g_annotations := [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))] }],
      m_declarations := [],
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
                        [((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "b"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0002.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 33 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0002.ll", start_line := 6,
                                start_col := 2, end_line := 6, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0002, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0002, Vellvm side**: the global `@b` is declared `align 16`, but Vellvm drops the explicit alignment and places it at an address that is not a multiple of 16, so the `align 16` load is UB. -/
theorem obs_D0002 : ObsV (interpreter [string.ofString "todo"] D0002) (.fin {} .ub) := by
  vstep [conv_D0002]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0002

