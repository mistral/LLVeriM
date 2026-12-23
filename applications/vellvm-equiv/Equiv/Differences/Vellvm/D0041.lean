import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0041

`differences/D-0041.ll`: `load i8, ptr @f` through a defined function's address, then `ret i32 0`. Vellvm gives every declared or defined function an 8-byte `alloca`'d slot at its address (`allocate_declaration`), so the load reads that slot and the program returns `i32 0`, as its `.vellvm-i.json` records. `D0041` is `differences/D-0041.v.ast` (from
`vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.

The store variant (b) `differences/D-0041-b.ll` (`store i64 0, ptr @f`, then `call i32 @f()`) is
proved the same way below: the store writes `@f`'s slot, the call still runs `@f`'s code, and the
program returns `i32 7`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0041
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0041.v.ast`. -/
def D0041 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "f")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041.ll") (8) (2) (8) (11)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "b"))), (INSTR_Load (TYPE_I 8) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "f"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041.ll") (12) (7) (12) (22)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041.ll") (13) (2) (13) (11)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0041 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0041)) =
    { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "f"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], []),
                dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0041.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 11 }]),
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
                        [((IId (Name (string.ofString "b")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 8))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "f")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0041.ll", start_line := 12,
                                  start_col := 7, end_line := 12, end_col := 22 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0041.ll", start_line := 13,
                                start_col := 2, end_line := 13, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0041, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0041, Vellvm side**: a load through `@f` reads its 8-byte slot; `i32 0`. -/
theorem obs_D0041 : ObsV (interpreter [string.ofString "todo"] D0041) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0041]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `differences/D-0041-b.v.ast`. -/
def D0041_b : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "f")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041-b.ll") (7) (2) (7) (11)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IVoid (0)), (INSTR_Store ((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "f"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041-b.ll") (11) (2) (11) (21)))]), (((IId (Name (string.ofString "r"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "f"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041-b.ll") (12) (6) (12) (20)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0041-b.ll") (13) (2) (13) (12)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0041_b : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0041_b)) =
    { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "f"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], []),
                dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0041-b.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 11 }]),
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
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 64), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "f")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0041-b.ll", start_line := 11,
                                  start_col := 2, end_line := 11, end_col := 21 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "f"))))
                                [] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0041-b.ll", start_line := 12,
                                  start_col := 6, end_line := 12, end_col := 20 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0041-b.ll", start_line := 13,
                                start_col := 2, end_line := 13, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0041_b, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0041-b, Vellvm side**: (b) a store through `@f` writes its slot, and the call still runs `@f`; `i32 7`. -/
theorem obs_D0041_b : ObsV (interpreter [string.ofString "todo"] D0041_b) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  vstep [conv_D0041_b]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0041

