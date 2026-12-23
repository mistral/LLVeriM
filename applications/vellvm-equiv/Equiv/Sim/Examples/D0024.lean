import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0024

`differences/D-0024.ll`: `@main` (void) calls `@callee(ptr poison)` whose parameter is
`dereferenceable_or_null(4)`. Vellvm checks nothing for a poison argument of this attribute
(`attr_is_noundef`, `assert_attrs_dereferenceable` act only on `dereferenceable` and on pointers), so
the call returns and `main` returns `void` (`DVALUE_None`). `D0024` is `differences/D-0024.ll` (from `vellvm -print-ast`, mechanically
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
namespace Equiv.Sim.Examples.D0024
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0024.ll`. -/
def D0024 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "callee")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[(PARAMATTR_Dereferenceable_or_null (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil))))]]) [] []) [(Name (string.ofString "x"))] ((mk_block (Anon (0)) [] [] (((IVoid (0)), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0024.ll") (6) (2) (6) (10)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function (TYPE_Void)
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "callee"))))) [(((TYPE_Pointer none), EXP_Poison), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0024.ll") (9) (21) (10) (31)))])] (((IVoid (1)), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0024.ll") (11) (2) (11) (10)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0024 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0024)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "callee"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs :=
                  ([], [[PARAMATTR_Dereferenceable_or_null (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]]),
                dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "x")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0024.ll", start_line := 6,
                                start_col := 2, end_line := 6, end_col := 10 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "x")] } },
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
                                (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "callee"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Poison), [])] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0024.ll", start_line := 9,
                                  start_col := 21, end_line := 10, end_col := 31 }])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0024.ll", start_line := 11,
                                start_col := 2, end_line := 11, end_col := 10 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0024, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

/-- `poison_of_dtyp` at a base type is poison (`dtyp_is_empty` is well-founded, so `vstep` does not
reduce it). -/
theorem poison_of_dtyp_base {P : Vellvm.Semantics.Interfaces.Params.Params} (b) :
    @poison_of_dtyp P (DTYPE_Base b) = @DVALUE_Base P (@DVALUE_Poison P) := by
  simp [poison_of_dtyp, dtyp_is_empty]

set_option maxRecDepth 200000 in
/-- **D-0024, Vellvm side**: Vellvm's run of `differences/D-0024.ll` returns `DVALUE_None`. -/
theorem obs_D0024 : ObsV (interpreter [] D0024) (.fin {} (.ret (DVALUE_None))) := by
  vstep [conv_D0024, poison_of_dtyp_base, Vellvm.Syntax.LLVMAst.attr_dereferenceable]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0024
