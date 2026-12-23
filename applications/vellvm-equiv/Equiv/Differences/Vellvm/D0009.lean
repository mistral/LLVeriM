import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0009

`differences/D-0009.ll`: the `alloca i32, align 4` lands at an address that is a multiple of 8 in Vellvm, so the `align 8` load succeeds and returns 5. `D0009` is `differences/D-0009.v.ast` (from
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

namespace Equiv.Differences.Vellvm.D0009
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0009.v.ast`. -/
def D0009 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0009.ll") (2) (7) (2) (26)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D5 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0009.ll") (3) (2) (3) (30)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0009.ll") (4) (7) (4) (32)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0009.ll") (5) (2) (5) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0009 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0009)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0009.ll", start_line := 2,
                                  start_col := 7, end_line := 2, end_col := 26 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0009.ll", start_line := 3,
                                  start_col := 2, end_line := 3, end_col := 30 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0009.ll", start_line := 4,
                                  start_col := 7, end_line := 4, end_col := 32 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0009.ll", start_line := 5,
                                start_col := 2, end_line := 5, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0009, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0009, Vellvm side**: the `alloca i32, align 4` lands at an address that is a multiple of 8 in Vellvm, so the `align 8` load succeeds and returns 5. -/
theorem obs_D0009 : ObsV (interpreter [string.ofString "todo"] D0009) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))) := by
  vstep [conv_D0009]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0009

