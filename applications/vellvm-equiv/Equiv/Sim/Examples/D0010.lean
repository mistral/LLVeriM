import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0010

`differences/D-0010.ll`: the constant expression `add nsw (i32 2147483647, i32 1)`
overflows. Vellvm evaluates the constant expression with its flag (`eval_iop`, `Add nsw`: poison),
so `icmp` gives poison and `br` on poison is undefined behaviour. `D0010` is
`differences/D-0010.ll` (from `vellvm -print-ast`), with its source positions. The proof
is symbolic execution by `vstep`: no kernel evaluation of the tree.

The statement runs `interpreter [] D0010` on the dump's top-level entities. The driver
(`VellvmDriver/Main.lean:31`, and `vellvm -i`) passes argv `["todo"]` and first applies
`link_all [p] []` (`resolve_module_refs`). Neither changes the result here: `main` takes no
parameters, so argv only changes `build_main_args`/`allocate_args`, and the program has no `!N` or
`#N` references, so linking is the identity.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Sim.Examples.D0010
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0010.ll`. -/
def D0010 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({
       blk_id := nm "entry", blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "c"), instr.INSTR_Op (exp.OP_ICmp false icmp.Eq (typ.TYPE_I 32)
            (exp.OP_IBinop (ibinop.Add false true) (typ.TYPE_I 32) (exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 (Decimal.uint.D1 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D4 (Decimal.uint.D8 (Decimal.uint.D3 (Decimal.uint.D6 (Decimal.uint.D4 (Decimal.uint.D7 Decimal.uint.Nil))))))))))))) (exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))
            (exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D2 (Decimal.uint.D1 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D4 (Decimal.uint.D8 (Decimal.uint.D3 (Decimal.uint.D6 (Decimal.uint.D4 (Decimal.uint.D8 Decimal.uint.Nil))))))))))))))),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 6, start_col := 7, end_line := 6, end_col := 63 }])],
       blk_term := ((instr_id.IVoid 0, terminator.TERM_Br (typ.TYPE_I 1, loc "c") (nm "yes") (nm "no")),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 7, start_col := 2, end_line := 7, end_col := 33 }]),
       blk_comments := none },
      [{ blk_id := nm "yes", blk_phis := [], blk_code := [],
          blk_term := ((instr_id.IVoid 1, terminator.TERM_Ret (typ.TYPE_I 32, exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))),
            [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 9, start_col := 2, end_line := 9, end_col := 11 }]),
          blk_comments := none },
       { blk_id := nm "no", blk_phis := [], blk_code := [],
          blk_term := ((instr_id.IVoid 2, terminator.TERM_Ret (typ.TYPE_I 32, exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil))))),
            [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 11, start_col := 2, end_line := 11, end_col := 11 }]),
          blk_comments := none }]) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0010 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0010)) =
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
                        [((IId (Name (string.ofString "c")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 32))
                                  (OP_IBinop (ibinop.Add false true) (DTYPE_Base (DTYPE_I 32))
                                    (EXP_Integer
                                      (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7.D4.D6.D3.D8.D4.D7.D4.D1.D2)))
                                    (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))
                                  (EXP_Integer
                                    (Number.IntDecimal (Decimal.Neg Decimal.Nil.D8.D4.D6.D3.D8.D4.D7.D4.D1.D2))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 63 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "c"))))
                              (Name (string.ofString "yes")) (Name (string.ofString "no"))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 33 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "yes"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 11 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "no"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0010.ll", start_line := 11,
                                start_col := 2, end_line := 11, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0010, nm, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- **D-0010, Vellvm side**: Vellvm's run of `differences/D-0010.ll` is undefined: the `nsw`
constant expression is poison, and so is the branch condition. -/
theorem obs_D0010 : ObsV (interpreter [] D0010) (.fin {} .ub) := by
  vstep [conv_D0010]
  -- `raiseUB` in the denotation reaches `fused_trigger`, which is not in `vstep`'s set.
  unfold fused_trigger
  simp only [ITree.bind_eq, bind_vis, bind_ret_l, unfold_trigger, subevent, ReSum.resum]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

end Equiv.Sim.Examples.D0010
