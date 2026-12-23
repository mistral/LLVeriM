import Equiv.Sim.VExamples
import Equiv.Sim.VDenote

/-!
# The Vellvm side of D-0037

D-0037 (freeze of poison). The program is LLVM2Lean's
`third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll`:
`%f = freeze i32 poison; %r = and i32 %f, 7; ret i32 %r`. `D0037` is its recorded Vellvm AST
`data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast`
(`vellvm -print-ast` 7f0610c, with its source positions), translated mechanically from Rocq term
syntax. Vellvm's `freeze` of poison draws a value (`Freeze.lean`, `freeze_base`), and its
executable `DrawE` handler answers the type's default value, 0 (`Handlers/Draw.lean`,
`handle_draw`; `default_dvalue_of_dtyp`). So `main` returns `i32 0`, as the recorded `vellvm -i`
run does (`freezepoison.ll.vellvm-i.json`).
The entry's own record `differences/D-0037.ll` is the same AST: it differs only in the
file name inside the source positions (`File_info`).

The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`), with the freeze and draw
definitions added to its set: no kernel evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0037
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `freezepoison.ll.v.ast` (see the module docstring). -/
def D0037 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "f"))), (INSTR_Op (OP_Freeze ((TYPE_I 32), EXP_Poison)))), [(METADATA_File_info (mk_file_info (string.ofString "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll") (3) (7) (3) (24)))]), (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_IBinop ibinop.And (TYPE_I 32) (EXP_Ident (ID_Local (Name (string.ofString "f")))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll") (4) (7) (4) (20)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll") (5) (2) (5) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0037 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0037)) =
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
                        [((IId (Name (string.ofString "f")),
                              INSTR_Op (OP_Freeze (DTYPE_Base (DTYPE_I 32), EXP_Poison))),
                            [METADATA_File_info
                                {
                                  filename :=
                                    string.ofString
                                      "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll",
                                  start_line := 3, start_col := 7, end_line := 3, end_col := 24 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "f"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))))),
                            [METADATA_File_info
                                {
                                  filename :=
                                    string.ofString
                                      "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll",
                                  start_line := 4, start_col := 7, end_line := 4, end_col := 20 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              {
                                filename :=
                                  string.ofString
                                    "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll",
                                start_line := 5, start_col := 2, end_line := 5, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0037, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, Vellvm.Utils.ListUtil.map_In, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0037, Vellvm side**: `freeze i32 poison` is 0 in Vellvm's executable semantics, so `main`
returns `i32 0` (argv `["todo"]`, as the drivers and `vellvm -i`). -/
theorem obs_D0037 : ObsV (interpreter [string.ofString "todo"] D0037) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0037, Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h, Vellvm.Semantics.Operations.Freeze.freeze_base, poison_of_dtyp, Vellvm.Semantics.LLVMEvents.draw, fused_draw, Vellvm.Semantics.Handlers.Draw.handle_draw, default_dvalue_of_dtyp, default_dvalue_base_of_dtyp_base, default_dvalue_of_dtyp_i, translate_vis, translate_ret, translate_tau, ITree.translate_bind]
  simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0037

