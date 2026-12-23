import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0001

`differences/D-0001.ll`: `@stack_object` returns the address of its own `alloca`, and
`@main` loads through it after the call has returned. Vellvm frees a frame's bytes when the call
returns (`MemPop`), so the load reads unallocated memory: undefined behaviour. `D0001` is
`differences/D-0001.ll` (from `vellvm -print-ast`), with its source positions. The proof is symbolic execution by `vstep`: no kernel evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Sim.Examples.D0001
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0001.ll`. -/
def D0001 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "stack_object", dc_type := typ.TYPE_Function (typ.TYPE_Pointer none) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({
       blk_id := raw_id.Anon 0, blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "alloc"), instr.INSTR_Alloca (typ.TYPE_I 32) []),
          [metadata.METADATA_File_info { filename := string.ofString "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll", start_line := 6, start_col := 11, end_line := 6, end_col := 21 }])],
       blk_term := ((instr_id.IVoid 0, terminator.TERM_Ret (typ.TYPE_Pointer none, loc "alloc")),
          [metadata.METADATA_File_info { filename := string.ofString "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll", start_line := 7, start_col := 2, end_line := 7, end_col := 16 }]),
       blk_comments := none }, []) },
  toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function typ.TYPE_Void [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({
       blk_id := raw_id.Anon 0, blk_phis := [],
       blk_code := [
        ((instr_id.IId (nm "alloc"), instr.INSTR_Call (typ.TYPE_Pointer none, exp.EXP_Ident (ident.ID_Global (nm "stack_object"))) [] [] []),
          [metadata.METADATA_File_info { filename := string.ofString "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll", start_line := 11, start_col := 10, end_line := 11, end_col := 35 }]),
        ((instr_id.IId (nm "res"), instr.INSTR_Load (typ.TYPE_I 32) (typ.TYPE_Pointer none, loc "alloc") []),
          [metadata.METADATA_File_info { filename := string.ofString "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll", start_line := 12, start_col := 9, end_line := 12, end_col := 29 }])],
       blk_term := ((instr_id.IVoid 0, terminator.TERM_Ret_void),
          [metadata.METADATA_File_info { filename := string.ofString "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll", start_line := 13, start_col := 2, end_line := 13, end_col := 10 }]),
       blk_comments := none }, []) }]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0001 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0001)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "stack_object"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "alloc")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                {
                                  filename :=
                                    string.ofString
                                      "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll",
                                  start_line := 6, start_col := 11, end_line := 6, end_col := 21 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "alloc"))))),
                          [METADATA_File_info
                              {
                                filename :=
                                  string.ofString
                                    "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll",
                                start_line := 7, start_col := 2, end_line := 7, end_col := 16 }]),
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
                        [((IId (Name (string.ofString "alloc")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer,
                                  EXP_Ident (ID_Global (Name (string.ofString "stack_object"))))
                                [] [] []),
                            [METADATA_File_info
                                {
                                  filename :=
                                    string.ofString
                                      "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll",
                                  start_line := 11, start_col := 10, end_line := 11, end_col := 35 }]),
                          ((IId (Name (string.ofString "res")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "alloc")))) []),
                            [METADATA_File_info
                                {
                                  filename :=
                                    string.ofString
                                      "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll",
                                  start_line := 12, start_col := 9, end_line := 12, end_col := 29 }])],
                      blk_term :=
                        ((IVoid 0, TERM_Ret_void),
                          [METADATA_File_info
                              {
                                filename :=
                                  string.ofString
                                    "third_party/llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll",
                                start_line := 13, start_col := 2, end_line := 13, end_col := 10 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0001, nm, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0001, Vellvm side**: Vellvm's run of `differences/D-0001.ll` is undefined: the load
through the pointer returned by `@stack_object` reads bytes that `MemPop` freed with its frame
(`Read_byte` finds no byte: `Mub`). -/
theorem obs_D0001 : ObsV (interpreter [] D0001) (.fin {} .ub) := by
  vstep [conv_D0001]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

end Equiv.Sim.Examples.D0001
