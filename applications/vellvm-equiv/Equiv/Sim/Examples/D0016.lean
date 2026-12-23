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
# The Vellvm side of D-0016

`differences/D-0016.ll`: `main` stores `<2 x i4> <1, poison>` in an `alloca i8`, then loads `i4`
under `!noundef`. Vellvm drops the padding bits, so the run ends with `ret void`. LLVM2Lean's side
is in the entry.
`D0016` is the AST from `vellvm -print-ast`, with its source positions.
`obs_D0016` is the observation of `TopLevel.interpreter` on it. The proof is symbolic execution by
`vload` (`Equiv.Sim.VLoad`), with `array_typ_of_texps` and `poison_of_dtyp` for the vector literal.
-/

namespace Equiv.Sim.Examples.D0016
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000 in
def D0016 : ll_toplevel_entities :=
[(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function (TYPE_Void)
        [] false) ([], []) [] []) [] ((mk_block (Anon 0) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 8) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0016.ll") 5 7 5 16))]), (((IVoid 0), (INSTR_Store ((TYPE_Vector (2) ((TYPE_I 4))), (EXP_Vector [((TYPE_I 4), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))), ((TYPE_I 4), EXP_Poison)])) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0016.ll") 6 2 6 42))]), (((IId (Name (string.ofString "res"))), (INSTR_Load (TYPE_I 4) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0016.ll") 7 9 7 38)), (METADATA_Pair (METADATA_Id (Name (string.ofString "noundef"))) (METADATA_Node []))])] (((IVoid 1), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0016.ll") 8 2 8 10))]) none), [])))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0016 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0016)) =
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
                        [((IId (Name (string.ofString "p")), INSTR_Alloca (DTYPE_Base (DTYPE_I 8)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0016.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 16 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (match vector_dtyp_base_dec (DTYPE_I 4) with
                                  | { decide := true, reflects_decide := reflects_decide } =>
                                    DTYPE_Array true 2 (DTYPE_Base (DTYPE_I 4))
                                  | { decide := false, reflects_decide := reflects_decide } => DTYPE_Base DTYPE_Void,
                                  EXP_Vector
                                    [(DTYPE_Base (DTYPE_I 4),
                                        EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))),
                                      (DTYPE_Base (DTYPE_I 4), EXP_Poison)])
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0016.ll", start_line := 6,
                                  start_col := 2, end_line := 6, end_col := 42 }]),
                          ((IId (Name (string.ofString "res")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 4))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0016.ll", start_line := 7,
                                  start_col := 9, end_line := 7, end_col := 38 },
                              (METADATA_Id (Name (string.ofString "noundef"))).METADATA_Pair (METADATA_Node [])])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0016.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 10 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0016, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, Function.comp,
    List.filter, ft_exp.ftexp, vector_dtyp_base_dec]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
set_option pp.proofs false in
theorem obs_D0016 : ObsV (interpreter [] D0016) (.fin {} (.ret DVALUE_None)) := by
  vload [conv_D0016, array_typ_of_texps, poison_of_dtyp]
  simp only [ObsV_Tau, ObsV_Ret, and_true, and_self]

end Equiv.Sim.Examples.D0016
