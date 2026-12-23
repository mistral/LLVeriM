import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0030

`differences/D-0030.ll`: the callee stashes its `ptr captures(address)` argument in `@slot`,
and `main` loads through the stashed copy after the call. Vellvm ignores `captures` (syntax only), so
the load reads `i32 5`. `D0030` is `differences/D-0030.ll` (from `vellvm -print-ast`, mechanically
transcribed), with its source positions. The proof is symbolic execution by `vstep`: no kernel
evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

open Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.LLVMAst.terminator Vellvm.Syntax.LLVMAst.metadata Vellvm.Syntax.LLVMAst.toplevel_entity Vellvm.Syntax.LLVMAst.instr_id Vellvm.Syntax.LLVMAst.conversion_type
namespace Equiv.Sim.Examples.D0030
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0030.ll`. -/
def D0030 : ll_toplevel_entities :=
 [(TLE_Global (mk_global (Name (string.ofString "slot")) (TYPE_Pointer none) false (some EXP_Null) false false [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "stash_address")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[(PARAMATTR_Captures ([(string.ofString "address")], []))]]) [] []) [(Name (string.ofString "p"))] ((mk_block (Anon (0)) [] [(((IVoid (0)), (INSTR_Store ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "slot"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (6) (2) (6) (25)))])] (((IVoid (1)), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (7) (2) (7) (10)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (11) (7) (11) (17)))]), (((IVoid (0)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (12) (2) (12) (21)))]), (((IVoid (1)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "stash_address"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (12) (21) (13) (34)))]), (((IId (Name (string.ofString "p"))), (INSTR_Load (TYPE_Pointer none) ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "slot"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (14) (7) (14) (26)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (15) (7) (15) (23)))])] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0030.ll") (16) (2) (16) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0030 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0030)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [],
      m_globals :=
        [{ g_ident := Name (string.ofString "slot"), g_typ := DTYPE_Base DTYPE_Pointer, g_constant := false,
            g_exp := some EXP_Null, g_externally_initialized := false, g_alias := false, g_annotations := [] }],
      m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "stash_address"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[PARAMATTR_Captures ([string.ofString "address"], [])]]), dc_attrs := [],
                dc_annotations := [] },
            df_args := [Name (string.ofString "p")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IVoid 0,
                              INSTR_Store (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "slot")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 6,
                                  start_col := 2, end_line := 6, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 7,
                                start_col := 2, end_line := 7, end_col := 10 }]),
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
                                { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 11,
                                  start_col := 7, end_line := 11, end_col := 17 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 12,
                                  start_col := 2, end_line := 12, end_col := 21 }]),
                          ((IVoid 1,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "stash_address"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 12,
                                  start_col := 21, end_line := 13, end_col := 34 }]),
                          ((IId (Name (string.ofString "p")),
                              INSTR_Load (DTYPE_Base DTYPE_Pointer)
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "slot")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 14,
                                  start_col := 7, end_line := 14, end_col := 26 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 15,
                                  start_col := 7, end_line := 15, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0030.ll", start_line := 16,
                                start_col := 2, end_line := 16, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0030, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

/-- Eight `BYTE_Pointer p i` bytes, in order, read back as the pointer `p`. -/
theorem m2d_ptr (p) :
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base
      ([BYTE_Pointer p N0, BYTE_Pointer p (Npos xH), BYTE_Pointer p (Npos xH.xO), BYTE_Pointer p (Npos xH.xI),
        BYTE_Pointer p (Npos xH.xO.xO), BYTE_Pointer p (Npos xH.xO.xI), BYTE_Pointer p (Npos xH.xI.xO),
        BYTE_Pointer p (Npos xH.xI.xI)] : List (dvalue_bv xH.xO.xO.xO)) DTYPE_Pointer
      = Vellvm.Semantics.EOU.raise_ret (DVALUE_Pointer p) := by
  simp [Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base, Vellvm.Semantics.MemoryBytes.absorb_pois,
    Vellvm.Semantics.EOU.catch_pois, Vellvm.Semantics.MemoryBytes.memory_bytes_to_pointer,
    Vellvm.Semantics.MemoryBytes.valid_pointer_bytes, Vellvm.Semantics.MemoryBytes.valid_pointer_byte, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 200000 in
/-- **D-0030, Vellvm side**: Vellvm's run of `differences/D-0030.ll` returns `DVALUE_I 32 (Integers.repr 32 5)`.

Beyond `vstep`: the global `@slot`'s allocation and initialisation now reduce inside `vstep`
(main's set; the explicit `allocate_global`/`initialize_global` unfolding is no longer needed). The
load of `@slot` reads eight `BYTE_Pointer` bytes back as a pointer, which `vstep` leaves stuck
(`memory_bytes_to_dvalue_base` is not in its set) and `m2d_ptr` rewrites; a `show … (id _)` gives
`vstep` a first rewrite, after which the outer `Tau` is folded back by `change`. -/
theorem obs_D0030 : ObsV (interpreter [] D0030) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))) := by
  vstep [conv_D0030]
  erw [m2d_ptr]
  show ObsV (id _) _
  vstep [conv_D0030, id_eq]
  change ObsV (Tau _) _
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0030
