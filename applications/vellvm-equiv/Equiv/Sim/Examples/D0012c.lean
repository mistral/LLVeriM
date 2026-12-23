import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0012-c

`differences/D-0012-c.ll` (harness cause A, `F3-1254.red.ll`): `store i64
-4182470795218163037`, then `load i1` of the first byte `0xa3` and `br` on it. Vellvm keeps the low
bit (1), so the `br` is defined and the program returns `i32 0` (LLVM2Lean: poison, then UB). `D0012c` is
`differences/D-0012-c.ll` (from `vellvm -print-ast`), with its source positions. The proof
is symbolic execution by `vstep`: no kernel evaluation of the tree.

The statement runs `interpreter [] D0012c` on the dump's top-level entities. The driver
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

namespace Equiv.Sim.Examples.D0012c
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0012-c.ll`. -/
def D0012c : ll_toplevel_entities :=
 [toplevel_entity.TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"), toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false, dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] }, df_args := [],
     df_instrs := ({
       blk_id := nm "entry", blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "p13"), instr.INSTR_Alloca (typ.TYPE_I 64) [annotation.ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))]), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 6, start_col := 9, end_line := 6, end_col := 29 }]),
        ((instr_id.IVoid 0, instr.INSTR_Store (typ.TYPE_I 64, exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D4 (Decimal.uint.D1 (Decimal.uint.D8 (Decimal.uint.D2 (Decimal.uint.D4 (Decimal.uint.D7 (Decimal.uint.D0 (Decimal.uint.D7 (Decimal.uint.D9 (Decimal.uint.D5 (Decimal.uint.D2 (Decimal.uint.D1 (Decimal.uint.D8 (Decimal.uint.D1 (Decimal.uint.D6 (Decimal.uint.D3 (Decimal.uint.D0 (Decimal.uint.D3 (Decimal.uint.D7 Decimal.uint.Nil)))))))))))))))))))))) (typ.TYPE_Pointer none, loc "p13") []), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 7, start_col := 2, end_line := 7, end_col := 42 }]),
        ((instr_id.IId (nm "v14"), instr.INSTR_Load (typ.TYPE_I 1) (typ.TYPE_Pointer none, loc "p13") []), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 8, start_col := 9, end_line := 8, end_col := 26 }])],
       blk_term := ((instr_id.IVoid 1, terminator.TERM_Br (typ.TYPE_I 1, loc "v14") (nm "Lt1") (nm "Lf2")), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 9, start_col := 2, end_line := 9, end_col := 36 }]),
       blk_comments := none },
      [{ blk_id := nm "Lt1", blk_phis := [], blk_code := [], blk_term := ((instr_id.IVoid 2, terminator.TERM_Br_1 (nm "Lm3")), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 11, start_col := 2, end_line := 11, end_col := 15 }]), blk_comments := none },
       { blk_id := nm "Lf2", blk_phis := [], blk_code := [], blk_term := ((instr_id.IVoid 3, terminator.TERM_Br_1 (nm "Lm3")), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 13, start_col := 2, end_line := 13, end_col := 15 }]), blk_comments := none },
       { blk_id := nm "Lm3", blk_phis := [], blk_code := [], blk_term := ((instr_id.IVoid 4, terminator.TERM_Ret (typ.TYPE_I 32, exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 15, start_col := 2, end_line := 15, end_col := 11 }]), blk_comments := none }]) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0012c : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0012c)) =
    { m_name := none, m_target := none,
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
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
                        [((IId (Name (string.ofString "p13")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 64))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 6,
                                  start_col := 9, end_line := 6, end_col := 29 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 64),
                                  EXP_Integer
                                    (Number.IntDecimal
                                      (Decimal.Neg
                                        Decimal.Nil.D7.D3.D0.D3.D6.D1.D8.D1.D2.D5.D9.D7.D0.D7.D4.D2.D8.D1.D4)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p13")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 7,
                                  start_col := 2, end_line := 7, end_col := 42 }]),
                          ((IId (Name (string.ofString "v14")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 1))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p13")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 8,
                                  start_col := 9, end_line := 8, end_col := 26 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "v14"))))
                              (Name (string.ofString "Lt1")) (Name (string.ofString "Lf2"))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 36 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "Lt1"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 2, TERM_Br_1 (Name (string.ofString "Lm3"))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 11,
                                start_col := 2, end_line := 11, end_col := 15 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "Lf2"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 3, TERM_Br_1 (Name (string.ofString "Lm3"))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 13,
                                start_col := 2, end_line := 13, end_col := 15 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "Lm3"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 4,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0012-c.ll", start_line := 15,
                                start_col := 2, end_line := 15, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0012c, nm, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- **D-0012-c, Vellvm side**: Vellvm's run of `differences/D-0012-c.ll` returns `i32 0`: the `load i1` keeps the low bit (1) of the byte `0xa3`, so the `br` is defined and both branches return 0. -/
theorem obs_D0012c : ObsV (interpreter [] D0012c) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0012c]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0012c
