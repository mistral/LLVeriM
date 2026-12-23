import Equiv.Sim.VExamples
import Equiv.Sim.VLoad
import Equiv.Sim.VRetype
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
/-!
# The Vellvm side of D-0015

`differences/D-0015.ll`: `main` calls `f(<2 x i32> noundef range(i32 0, 0) <5, 6>)` and returns `i32 0`. Vellvm does not
apply `range` to a vector parameter, so the run ends with `i32 0`. LLVM2Lean's side is in the entry.
`D0015` is `differences/D-0015.ll` (from `vellvm -print-ast`), with its source positions.
`obs_D0015` is the observation of `TopLevel.interpreter` on it, the value in
`differences/D-0015.ll`. The proof is symbolic execution by `vload` (`Equiv.Sim.VLoad`), with `vector_dtyp_base_dec` in the conversion's simp set.
-/

namespace Equiv.Sim.Examples.D0015
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0015 : ll_toplevel_entities :=
[(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "f")) (TYPE_Function (TYPE_Void)
        [(TYPE_Vector (2) ((TYPE_I 32)))] false) ([], [[PARAMATTR_Noundef, (PARAMATTR_Range (TYPE_I 32) (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))) (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))]]) [] []) [(Name (string.ofString "x"))] ((mk_block (Anon 0) [] [] (((IVoid 0), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0015.ll") 3 2 3 10))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IVoid 0), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "f"))))) [(((TYPE_Vector (2) ((TYPE_I 32))), (EXP_Vector [((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D5 Decimal.uint.Nil))))), ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D6 Decimal.uint.Nil)))))])), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0015.ll") 5 20 6 40))])] (((IVoid 1), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0015.ll") 7 2 7 11))]) none), [])))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0015 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0015)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "f"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs :=
                  ([],
                    [[PARAMATTR_Noundef,
                        PARAMATTR_Range (TYPE_I 32) (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))
                          (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))]]),
                dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "x")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0015.ll", start_line := 3,
                                start_col := 2, end_line := 3, end_col := 10 }]),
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
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "f"))))
                                [((match vector_dtyp_base_dec (DTYPE_I 32) with
                                      | { decide := true, reflects_decide := reflects_decide } =>
                                        DTYPE_Array true 2 (DTYPE_Base (DTYPE_I 32))
                                      | { decide := false, reflects_decide := reflects_decide } =>
                                        DTYPE_Base DTYPE_Void,
                                      EXP_Vector
                                        [(DTYPE_Base (DTYPE_I 32),
                                            EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5))),
                                          (DTYPE_Base (DTYPE_I 32),
                                            EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6)))]),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0015.ll", start_line := 5,
                                  start_col := 20, end_line := 6, end_col := 40 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0015.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0015, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp, vector_dtyp_base_dec]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
set_option pp.proofs false in
theorem obs_D0015 : ObsV (interpreter [] D0015) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vload [conv_D0015]
  simp only [ObsV_Tau, ObsV_Ret, and_true, and_self]

end Equiv.Sim.Examples.D0015
