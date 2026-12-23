import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0043

`differences/D-0043.ll`: `free` of `%z`, a pointer with the `malloc` block's provenance at address 0 (a `getelementptr` without `inbounds` by `-ptrtoint %p`). Vellvm's `handle_free` tests the address only, finds 0, and does nothing, so the program returns 3. `D0043` is `differences/D-0043.ll` (from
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

namespace Equiv.Differences.Vellvm.D0043
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0043.ll`. -/
def D0043 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil)))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0043.ll") (4) (6) (4) (31)))]), (((IId (Name (string.ofString "a"))), (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "p")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0043.ll") (5) (7) (5) (29)))]), (((IId (Name (string.ofString "n"))), (INSTR_Op (OP_IBinop (ibinop.Sub false false) (TYPE_I 64) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))) (EXP_Ident (ID_Local (Name (string.ofString "a"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0043.ll") (6) (7) (6) (20)))]), (((IId (Name (string.ofString "z"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p")))))) [((TYPE_I 64), (EXP_Ident (ID_Local (Name (string.ofString "n")))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0043.ll") (7) (7) (7) (39)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "z"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0043.ll") (7) (39) (8) (25)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0043.ll") (9) (2) (9) (11)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0043 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0043)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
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
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0043.ll", start_line := 4,
                                  start_col := 6, end_line := 4, end_col := 31 }]),
                          ((IId (Name (string.ofString "a")),
                              INSTR_Op
                                (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "p")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0043.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 29 }]),
                          ((IId (Name (string.ofString "n")),
                              INSTR_Op
                                (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))
                                  (EXP_Ident (ID_Local (Name (string.ofString "a")))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0043.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 20 }]),
                          ((IId (Name (string.ofString "z")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                  [(DTYPE_Base (DTYPE_I 64), EXP_Ident (ID_Local (Name (string.ofString "n"))))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0043.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 39 }]),
                          ((IVoid 0,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "z")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0043.ll", start_line := 7,
                                  start_col := 39, end_line := 8, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0043.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0043, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0043, Vellvm side**: `free(%z)` with `%z` at address 0 is a no-op (Vellvm tests the address only), so `main` returns `i32 3`. -/
theorem obs_D0043 : ObsV (interpreter [string.ofString "todo"] D0043) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))) := by
  vstep [conv_D0043]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0043

