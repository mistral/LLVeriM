import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0012-b

`differences/D-0012-b.ll` (harness cause A, `F3-2.red.ll`): `store i128 -12` into a 16-byte
alloca, then `load i12`. Vellvm keeps the low twelve bits of the bytes `0xf4 0xff`
(`concat_bytes_Z_mixed`), so the program returns `i32 4084`. `D0012b` is
`differences/D-0012-b.ll` (from `vellvm -print-ast`), with its source positions. The proof
is symbolic execution by `vstep`: no kernel evaluation of the tree.

The statement runs `interpreter [] D0012b` on the dump's top-level entities. The driver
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

namespace Equiv.Sim.Examples.D0012b
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0012-b.ll`. -/
def D0012b : ll_toplevel_entities :=
 [toplevel_entity.TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"), toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false, dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] }, df_args := [],
     df_instrs := ({
       blk_id := nm "entry", blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "p4"), instr.INSTR_Alloca (typ.TYPE_Array 16 (typ.TYPE_I 8)) [annotation.ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))]), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 6, start_col := 8, end_line := 6, end_col := 34 }]),
        ((instr_id.IVoid 0, instr.INSTR_Store (typ.TYPE_I 128, exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Neg (Decimal.uint.D1 (Decimal.uint.D2 Decimal.uint.Nil))))) (typ.TYPE_Pointer none, loc "p4") []), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 7, start_col := 2, end_line := 7, end_col := 25 }]),
        ((instr_id.IId (nm "v5"), instr.INSTR_Load (typ.TYPE_I 12) (typ.TYPE_Pointer none, loc "p4") []), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 8, start_col := 8, end_line := 8, end_col := 25 }]),
        ((instr_id.IId (nm "v55"), instr.INSTR_Op (exp.OP_Conversion (CONV_Pure (Zext false)) (typ.TYPE_I 12) (loc "v5") (typ.TYPE_I 32))), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 9, start_col := 9, end_line := 9, end_col := 28 }])],
       blk_term := ((instr_id.IVoid 1, terminator.TERM_Ret (typ.TYPE_I 32, loc "v55")), [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 10, start_col := 2, end_line := 10, end_col := 14 }]),
       blk_comments := none }, []) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0012b : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0012b)) =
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
                        [((IId (Name (string.ofString "p4")),
                              INSTR_Alloca (DTYPE_Array false 16 (DTYPE_Base (DTYPE_I 8)))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 6,
                                  start_col := 8, end_line := 6, end_col := 34 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 128),
                                  EXP_Integer (Number.IntDecimal (Decimal.Neg Decimal.Nil.D2.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p4")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 7,
                                  start_col := 2, end_line := 7, end_col := 25 }]),
                          ((IId (Name (string.ofString "v5")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 12))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p4")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 8,
                                  start_col := 8, end_line := 8, end_col := 25 }]),
                          ((IId (Name (string.ofString "v55")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 12))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v5")))) (DTYPE_Base (DTYPE_I 32)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 9,
                                  start_col := 9, end_line := 9, end_col := 28 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v55"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0012-b.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 14 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0012b, nm, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0012-b, Vellvm side**: Vellvm's run of `differences/D-0012-b.ll` returns `i32 4084` (0xff4): the low twelve bits of the bytes `0xf4 0xff` of `i128 -12`. -/
theorem obs_D0012b : ObsV (interpreter [] D0012b) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4084)))) := by
  vstep [conv_D0012b]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0012b
