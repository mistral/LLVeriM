import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0001-b

`differences/D-0001-b.ll`: `@escape_local` returns the address of its own `alloca`, and
`@main` passes it to `@take_deref4`, whose parameter is `dereferenceable(4)`. Vellvm frees a
frame's bytes when the call returns (`MemPop`), and checks `dereferenceable(4)` at the call by
reading the 4 bytes (`assert_dereferenceable`, Vellvm/Semantics/Attributes.lean:325-334), so the
read finds no byte: undefined behaviour. `D0001b` is `differences/D-0001-b.ll` (from
`vellvm -print-ast`, mechanically transcribed), with its source positions. The proof is symbolic
execution by `vstep`: no kernel evaluation of the tree.

Rule 6: the mutation `D0001bNoAttr` drops the attribute (`ptr %p` instead of
`ptr dereferenceable(4) %p`, nothing else changed). Its run returns `i32 0`, so the UB of
`obs_D0001b` comes from the attribute's check.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

open Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.LLVMAst.terminator Vellvm.Syntax.LLVMAst.metadata Vellvm.Syntax.LLVMAst.toplevel_entity Vellvm.Syntax.LLVMAst.instr_id Vellvm.Syntax.LLVMAst.conversion_type
namespace Equiv.Sim.Examples.D0001b
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The top-level entities of D-0001-b, with the parameter attributes of `@take_deref4` as an
argument: `D0001b` is the dump, `D0001bNoAttr` the mutation. -/
def withAttrs (pa : List param_attr) : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "take_deref4")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_Pointer none)] false) ([], [pa]) [] []) [(Name (string.ofString "p"))] ((mk_block (Anon (0)) [] [] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0001-b.ll") (3) (2) (3) (11)))]) none), []))),
  (TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "escape_local")) (TYPE_Function ((TYPE_Pointer none))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0001-b.ll") (7) (7) (7) (17)))])] (((IVoid (0)), (TERM_Ret ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0001-b.ll") (8) (2) (8) (12)))]) none), []))),
  (TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "escape_local"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0001-b.ll") (12) (6) (12) (31)))]), (((IId (Name (string.ofString "r"))), (INSTR_Call ((TYPE_I 32), (EXP_Ident (ID_Global (Name (string.ofString "take_deref4"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0001-b.ll") (13) (6) (13) (36)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0001-b.ll") (14) (2) (14) (12)))]) none), [])))]

/-- `differences/D-0001-b.ll`. -/
def D0001b : ll_toplevel_entities :=
  withAttrs [(PARAMATTR_Dereferenceable (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil))))]

/-- The rule-6 mutation: `D-0001-b.ll` without `dereferenceable(4)`. -/
def D0001bNoAttr : ll_toplevel_entities := withAttrs []

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Their converted `mcfg`, for any parameter attributes of `@take_deref4`. -/
theorem conv_withAttrs (pa : List param_attr) : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (withAttrs pa))) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "take_deref4"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [pa]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "p")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0001-b.ll", start_line := 3,
                                start_col := 2, end_line := 3, end_col := 11 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "p")] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "escape_local"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0001-b.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 17 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0001-b.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 12 }]),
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer,
                                  EXP_Ident (ID_Global (Name (string.ofString "escape_local"))))
                                [] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0001-b.ll", start_line := 12,
                                  start_col := 6, end_line := 12, end_col := 31 }]),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Call
                                (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "take_deref4"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0001-b.ll", start_line := 13,
                                  start_col := 6, end_line := 13, end_col := 36 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0001-b.ll", start_line := 14,
                                start_col := 2, end_line := 14, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, withAttrs, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

set_option maxRecDepth 200000 in
/-- **D-0001-b, Vellvm side**: Vellvm's run of `differences/D-0001-b.ll` is undefined: the
`dereferenceable(4)` check of `@take_deref4`'s argument reads the bytes of `@escape_local`'s
`alloca`, which `MemPop` freed with its frame (`Read_byte` finds no byte: `Mub`). -/
theorem obs_D0001b : ObsV (interpreter [] D0001b) (.fin {} .ub) := by
  vstep [D0001b, conv_withAttrs, Vellvm.Syntax.LLVMAst.attr_dereferenceable,
    Vellvm.Semantics.DynamicValues.dvalue_well_defined, Vellvm.Semantics.DynamicValues.dvalue_base_well_defined,
    Vellvm.Semantics.Attributes.assert_dereferenceable]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Rule 6, the mutation**: without `dereferenceable(4)` the same program returns `i32 0` in
Vellvm, so the UB of `obs_D0001b` is the attribute's check. -/
theorem obs_D0001bNoAttr : ObsV (interpreter [] D0001bNoAttr) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [D0001bNoAttr, conv_withAttrs]
  conv => pattern (Std.TreeMap.maxKey? _); reduce
  simp only [Std.DTreeMap.Internal.Impl.maxKey?]
  conv => pattern (Z.of_N _); reduce
  simp only [Vellvm.Semantics.Interfaces.IPtr.from_Z, EOU_bind_ret, EOU_pure_eq, memS_bind_Mret]
  vstep [memM_interp_Mget, memM_interp_Mput, memS_bind_Mret, D0001bNoAttr, conv_withAttrs]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples.D0001b
