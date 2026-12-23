import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0020

`differences/D-0020.ll`: an `alloca i32`'s address is returned through `ptrtoint` and `trunc`; Vellvm's allocator places it at 44, so the program returns 44. `D0020` is `differences/D-0020.ll` (from
`vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.

`argv` is `["todo"]`, the argument list both Vellvm executables (vellvm -i and
Vellvm in Lean) pass to `interpreter`. D-0020's value depends on it: the argument strings are
allocated before `main`'s `alloca`, so the address, and the result 44, move with them (28 with
`[]`). The other Vellvm-side files use the same `argv`, and their results do not
depend on the address.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0020
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0020.ll`. -/
def D0020 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0020.ll") (3) (7) (3) (17)))]), (((IId (Name (string.ofString "i"))), (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "p")))) (TYPE_I 64)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0020.ll") (4) (7) (4) (29)))]), (((IId (Name (string.ofString "t"))), (INSTR_Op (OP_Conversion (CONV_Pure (Trunc false false)) (TYPE_I 64) (EXP_Ident (ID_Local (Name (string.ofString "i")))) (TYPE_I 32)))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0020.ll") (5) (7) (5) (26)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "t"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0020.ll") (6) (2) (6) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0020 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0020)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0020.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 17 }]),
                          ((IId (Name (string.ofString "i")),
                              INSTR_Op
                                (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "p")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0020.ll", start_line := 4,
                                  start_col := 7, end_line := 4, end_col := 29 }]),
                          ((IId (Name (string.ofString "t")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Trunc false false)) (DTYPE_Base (DTYPE_I 64))
                                  (EXP_Ident (ID_Local (Name (string.ofString "i")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0020.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 26 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "t"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0020.ll", start_line := 6,
                                start_col := 2, end_line := 6, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0020, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0020, Vellvm side**: an `alloca i32`'s address is returned through `ptrtoint` and `trunc`; Vellvm's allocator places it at 44, so the program returns 44. -/
theorem obs_D0020 : ObsV (interpreter [string.ofString "todo"] D0020) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 44)))) := by
  vstep [conv_D0020]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0020

