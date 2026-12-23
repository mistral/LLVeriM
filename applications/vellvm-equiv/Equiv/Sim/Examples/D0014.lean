import Equiv.Sim.VExamples
import Equiv.Sim.VLoad
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
/-!
# The Vellvm side of D-0014

`differences/D-0014.ll`: `main` calls `callee(ptr byval(i32) null)`. Vellvm passes the pointer itself and makes no copy, so
the run ends with `ret void` (Vellvm's harness prints `none`). LLVM2Lean's side is in the entry.
`D0014` is `differences/D-0014.ll` (from `vellvm -print-ast`), with its source positions.
`obs_D0014` is the observation of `TopLevel.interpreter` on it, the value in
`differences/D-0014.ll`. The proof is symbolic execution by `vload` (`Equiv.Sim.VLoad`).
-/

namespace Equiv.Sim.Examples.D0014
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0014 : ll_toplevel_entities :=
[(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "callee")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[PARAMATTR_Byval (TYPE_I 32)]]) [] []) [(Name (string.ofString "p"))] ((mk_block (Anon 0) [] [] (((IVoid 0), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0014.ll") 5 2 5 10))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function (TYPE_Void)
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IVoid 0), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "callee"))))) [(((TYPE_Pointer none), EXP_Null), [PARAMATTR_Byval (TYPE_I 32)])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0014.ll") 8 21 9 40))])] (((IVoid 1), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0014.ll") 10 2 10 10))]) none), [])))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0014 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0014)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "callee"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[PARAMATTR_Byval (TYPE_I 32)]]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "p")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0014.ll", start_line := 5,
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
                        [((IVoid 0,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "callee"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Null), [PARAMATTR_Byval (TYPE_I 32)])] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0014.ll", start_line := 8,
                                  start_col := 21, end_line := 9, end_col := 40 }])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0014.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 10 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0014, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
set_option pp.proofs false in
theorem obs_D0014 : ObsV (interpreter [] D0014) (.fin {} (.ret DVALUE_None)) := by
  vload [conv_D0014, vgepI, vgepH, allocate_global, initialize_global, g_alias, g_typ, g_ident, g_exp]
  simp only [ObsV_Tau, ObsV_Ret, and_true, and_self]

end Equiv.Sim.Examples.D0014
