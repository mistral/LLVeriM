import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0012

`differences/D-0012.ll`: a `load i4` from a byte stored as `i8 0xf5`. Vellvm keeps the low
four bits of the byte (`concat_bytes_Z_mixed`), so the program returns `i64 5`. `D0012` is
`differences/D-0012.ll` (from `vellvm -print-ast`), with its source positions. The proof
is symbolic execution by `vstep`: no kernel evaluation of the tree.

The statement runs `interpreter [] D0012` on the dump's top-level entities. The driver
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

namespace Equiv.Sim.Examples.D0012
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0012.ll`. -/
def D0012 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function (typ.TYPE_I 64) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({
       blk_id := raw_id.Anon 0, blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "p"), instr.INSTR_Alloca (typ.TYPE_I 8) []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 5, start_col := 7, end_line := 5, end_col := 16 }]),
        ((instr_id.IVoid 0, instr.INSTR_Store (typ.TYPE_I 8, int (Decimal.uint.D2 (Decimal.uint.D4 (Decimal.uint.D5 Decimal.uint.Nil)))) (typ.TYPE_Pointer none, loc "p") []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 6, start_col := 2, end_line := 6, end_col := 22 }]),
        ((instr_id.IId (nm "v"), instr.INSTR_Load (typ.TYPE_I 4) (typ.TYPE_Pointer none, loc "p") []),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 7, start_col := 7, end_line := 7, end_col := 22 }]),
        ((instr_id.IId (nm "r"), instr.INSTR_Op (exp.OP_Conversion (CONV_Pure (Zext false)) (typ.TYPE_I 4)
            (loc "v") (typ.TYPE_I 64))),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 8, start_col := 7, end_line := 8, end_col := 24 }])],
       blk_term := ((instr_id.IVoid 1, terminator.TERM_Ret (typ.TYPE_I 64, loc "r")),
          [metadata.METADATA_File_info { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 9, start_col := 2, end_line := 9, end_col := 12 }]),
       blk_comments := none }, []) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0012 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0012)) =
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
                                { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 16 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 8),
                                  EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D4.D2)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 6,
                                  start_col := 2, end_line := 6, end_col := 22 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 4))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 22 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 4))
                                  (EXP_Ident (ID_Local (Name (string.ofString "v")))) (DTYPE_Base (DTYPE_I 64)))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 8,
                                  start_col := 7, end_line := 8, end_col := 24 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret (DTYPE_Base (DTYPE_I 64), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0012.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0012, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0012, Vellvm side**: Vellvm's run of `differences/D-0012.ll` returns `i64 5`, the low four
bits of `0xf5`. -/
theorem obs_D0012 : ObsV (interpreter [] D0012) (.fin {} (.ret (DVALUE_I 64 (Integers.repr 64 5)))) := by
  vstep [conv_D0012]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0012
