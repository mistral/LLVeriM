import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0028

`differences/D-0028.ll`: `llvm.lifetime.start`/`end` are absent from Vellvm's
`intrinsic_table`, so the first call, `call void @llvm.lifetime.start.p0(ptr %p)`, is an external
call left to the driver, which stops ("Uninterpreted Call"): Vellvm makes no claim (`noClaim
.vExternalCall`). The same holds for the `store` after `lifetime.end` variant
`differences/D-0028-b.ll` (`obs_D0028_sae`; `D0028_b` is its `.v.ast`).
`D0028` is `differences/D-0028.ll` (from `vellvm -print-ast`,
with its source positions), translated mechanically from Rocq term syntax. The proof is symbolic
execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0028
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0028.ll`. -/
def D0028 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "llvm.lifetime.start.p0")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[(PARAMATTR_Captures ([], []))]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "llvm.lifetime.end.p0")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[(PARAMATTR_Captures ([], []))]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028.ll") (5) (7) (5) (17)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.start.p0"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028.ll") (5) (17) (6) (43)))]), (((IVoid (1)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D5 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028.ll") (7) (2) (7) (21)))]), (((IVoid (2)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.end.p0"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028.ll") (7) (21) (8) (41)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028.ll") (9) (7) (9) (23)))])] (((IVoid (3)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028.ll") (10) (2) (10) (12)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0028 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0028)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "llvm.lifetime.start.p0"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[PARAMATTR_Captures ([], [])]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "llvm.lifetime.end.p0"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[PARAMATTR_Captures ([], [])]]), dc_attrs := [], dc_annotations := [] }],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[], []]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "argc"), Name (string.ofString "argv")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 17 }]),
                          ((IVoid 0,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.start.p0"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028.ll", start_line := 5,
                                  start_col := 17, end_line := 6, end_col := 43 }]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028.ll", start_line := 7,
                                  start_col := 2, end_line := 7, end_col := 21 }]),
                          ((IVoid 2,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.end.p0"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028.ll", start_line := 7,
                                  start_col := 21, end_line := 8, end_col := 41 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028.ll", start_line := 9,
                                  start_col := 7, end_line := 9, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 3,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0028.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0028, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

/-- `differences/D-0028-b.ll`: the `store` after `lifetime.end` variant (`store i32 6`
before the `load`; LLVM2Lean side `D0028_store_after_end`). -/
def D0028_b : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "llvm.lifetime.start.p0")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[(PARAMATTR_Captures ([], []))]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "llvm.lifetime.end.p0")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[(PARAMATTR_Captures ([], []))]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 32) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (5) (7) (5) (17)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.start.p0"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (5) (17) (6) (43)))]), (((IVoid (1)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D5 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (7) (2) (7) (21)))]), (((IVoid (2)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.end.p0"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (7) (21) (8) (41)))]), (((IVoid (3)), (INSTR_Store ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D6 Decimal.uint.Nil))))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (9) (2) (9) (21)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_I 32) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (10) (7) (10) (23)))])] (((IVoid (4)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "v"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0028-b.ll") (11) (2) (11) (12)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0028_b : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0028_b)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "llvm.lifetime.start.p0"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[PARAMATTR_Captures ([], [])]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "llvm.lifetime.end.p0"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[PARAMATTR_Captures ([], [])]]), dc_attrs := [], dc_annotations := [] }],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[], []]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "argc"), Name (string.ofString "argv")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")), INSTR_Alloca (DTYPE_Base (DTYPE_I 32)) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 17 }]),
                          ((IVoid 0,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.start.p0"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 5,
                                  start_col := 17, end_line := 6, end_col := 43 }]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 7,
                                  start_col := 2, end_line := 7, end_col := 21 }]),
                          ((IVoid 2,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "llvm.lifetime.end.p0"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 7,
                                  start_col := 21, end_line := 8, end_col := 41 }]),
                          ((IVoid 3,
                              INSTR_Store
                                (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 9,
                                  start_col := 2, end_line := 9, end_col := 21 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 32))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 10,
                                  start_col := 7, end_line := 10, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 4,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "v"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0028-b.ll", start_line := 11,
                                start_col := 2, end_line := 11, end_col := 12 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0028_b, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in, List.any]

/-- An external call ends Vellvm's run with `noClaim .vExternalCall` (`V.node`, Obs.lean): the
interpreter has no model of an undeclared external function. Local, in the style of
`ObsV_Vis_UB` (VLaws.lean). -/
theorem ObsV_Vis_ExternalCall (t : dtyp) (f : dvalue) (args : List (dtyp × dvalue))
    (k : dvalue → V.Tree) (o : Out) (e : End dvalue) :
    ObsV (Vis (.inl1 (ExternalCall t f args)) k : V.Tree) (.fin o e) ↔
      o = {} ∧ e = .noClaim .vExternalCall := by
  rw [ObsV_of_node_inr (t := (Vis (.inl1 (ExternalCall t f args)) k : V.Tree))
    (e := .noClaim .vExternalCall) (by simp [V.node, observe_Vis])]
  simp

set_option maxRecDepth 200000 in
/-- **Vellvm**: the run stops at the first call, `call void @llvm.lifetime.start.p0(ptr %p)`, an
external call (`ExternalCall`), so Vellvm makes no claim. The `store` after `lifetime.end` variant
is `obs_D0028_sae` below. -/
theorem obs_D0028 : ObsV (interpreter [string.ofString "todo"] D0028) (.fin {} (.noClaim .vExternalCall)) := by
  vstep [conv_D0028, external_call, ITree.fmap_eq, ITree.map_eq_bind]
  simp only [ObsV_Tau, ObsV_Vis_ExternalCall, and_self]

/-- **Mutation**: Vellvm does not return 5, the value a `lifetime.*`-as-no-op reading would load
(the review's premise "no-op in Vellvm", D-0028 class: line). -/
theorem not_obs_D0028_ret5 :
    ¬ ObsV (interpreter [string.ofString "todo"] D0028)
        (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))) := by
  intro h
  cases ObsV.unique obs_D0028 h

/-- **Mutation**: nor is it UB. -/
theorem not_obs_D0028_ub : ¬ ObsV (interpreter [string.ofString "todo"] D0028) (.fin {} .ub) := by
  intro h
  cases ObsV.unique obs_D0028 h

set_option maxRecDepth 200000 in
/-- **Vellvm**, the `store` after `lifetime.end` variant (`differences/D-0028-b.ll`): the run
stops at the same first call, `call void @llvm.lifetime.start.p0(ptr %p)`, so Vellvm makes no claim,
where LLVM2Lean gives UB "store to a stack object outside its lifetime" (`D0028_store_after_end`). -/
theorem obs_D0028_sae :
    ObsV (interpreter [string.ofString "todo"] D0028_b) (.fin {} (.noClaim .vExternalCall)) := by
  vstep [conv_D0028_b, external_call, ITree.fmap_eq, ITree.map_eq_bind]
  simp only [ObsV_Tau, ObsV_Vis_ExternalCall, and_self]

/-- **Mutation**: the variant is not UB in Vellvm (the LLVM2Lean outcome, `D0028_store_after_end`). -/
theorem not_obs_D0028_sae_ub :
    ¬ ObsV (interpreter [string.ofString "todo"] D0028_b) (.fin {} .ub) := by
  intro h
  cases ObsV.unique obs_D0028_sae h

/-- **Mutation**: nor does it return 6, the value a `lifetime.*`-as-no-op reading would load. -/
theorem not_obs_D0028_sae_ret6 :
    ¬ ObsV (interpreter [string.ofString "todo"] D0028_b)
        (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 6)))) := by
  intro h
  cases ObsV.unique obs_D0028_sae h

end Equiv.Differences.Vellvm.D0028
