import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0013

`differences/D-0013.ll`: `@init_reads_first`, whose argument is `initializes((0, 4))`, loads
from it before storing. Vellvm does not enforce `initializes`, so the load reads the caller's `9`
and the program returns `i32 9`. `D0013` is `differences/D-0013.ll` (from
`vellvm -print-ast`), with its source positions. The proof is symbolic execution by `vstep`: no
kernel evaluation of the tree.

The statement runs `interpreter [] D0013` on the dump's top-level entities. The driver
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

namespace Equiv.Sim.Examples.D0013
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0013.ll`. -/
def D0013 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "init_reads_first",
                       dc_type := typ.TYPE_Function (typ.TYPE_I 32) [typ.TYPE_Pointer none] false,
                       dc_param_attrs := ([], [[param_attr.PARAMATTR_Initializes [(Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)), Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))]]]),
                       dc_attrs := [], dc_annotations := [] },
     df_args := [nm "p"],
     df_instrs := ({
       blk_id := raw_id.Anon 0, blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "v"), instr.INSTR_Load (typ.TYPE_I 32) (typ.TYPE_Pointer none, loc "p") []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 5, start_col := 7, end_line := 5, end_col := 23 }]),
        ((instr_id.IVoid 0, instr.INSTR_Store (typ.TYPE_I 32, int (Decimal.uint.D1 Decimal.uint.Nil)) (typ.TYPE_Pointer none, loc "p") []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 6, start_col := 2, end_line := 6, end_col := 21 }])],
       blk_term := ((instr_id.IVoid 1, terminator.TERM_Ret (typ.TYPE_I 32, loc "v")),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 7, start_col := 2, end_line := 7, end_col := 12 }]),
       blk_comments := none }, []) },
  toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({
       blk_id := raw_id.Anon 0, blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "a"), instr.INSTR_Alloca (typ.TYPE_I 32) []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 11, start_col := 7, end_line := 11, end_col := 17 }]),
        ((instr_id.IVoid 0, instr.INSTR_Store (typ.TYPE_I 32, int (Decimal.uint.D9 Decimal.uint.Nil)) (typ.TYPE_Pointer none, loc "a") []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 12, start_col := 2, end_line := 12, end_col := 21 }]),
        ((instr_id.IId (nm "v"), instr.INSTR_Call (typ.TYPE_I 32, exp.EXP_Ident (ident.ID_Global (nm "init_reads_first")))
            [((typ.TYPE_Pointer none, loc "a"), [])] [] []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 13, start_col := 6, end_line := 13, end_col := 41 }])],
       blk_term := ((instr_id.IVoid 1, terminator.TERM_Ret (typ.TYPE_I 32, loc "v")),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 14, start_col := 2, end_line := 14, end_col := 12 }]),
       blk_comments := none }, []) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0013 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0013)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "init_reads_first"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs :=
                  ([],
                    [[PARAMATTR_Initializes
                          [(Number.IntDecimal (Decimal.Pos Decimal.Nil.D0),
                              Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]]]),
                dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "p")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 23 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 6,
                                  start_col := 2, end_line := 6, end_col := 21 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 12 }]),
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
                        [((IId (Name (string.ofString "a")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 11,
                                  start_col := 7, end_line := 11, end_col := 17 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 12,
                                  start_col := 2, end_line := 12, end_col := 21 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Call
                                (DTYPE_Base (DTYPE_I 32),
                                  EXP_Ident (ID_Global (Name (string.ofString "init_reads_first"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 13,
                                  start_col := 6, end_line := 13, end_col := 41 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0013.ll", start_line := 14,
                                start_col := 2, end_line := 14, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0013, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0013, Vellvm side**: Vellvm's run of `differences/D-0013.ll` returns `i32 9`: the
`initializes` attribute does not make the first load poison. -/
theorem obs_D0013 : ObsV (interpreter [] D0013) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 9)))) := by
  vstep [conv_D0013]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0013
