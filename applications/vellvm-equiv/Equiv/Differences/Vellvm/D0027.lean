import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0027

`differences/D-0027.ll`: the padding byte at offset 1 of `@g = global {i8, i32}` is poison in Vellvm, so the branch on the comparison of that byte is UB. `D0027` is `differences/D-0027.ll` (from
`vellvm -print-ast` 7f0610c, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0027
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0027.ll`. -/
def D0027 : ll_toplevel_entities :=
 [(TLE_Type_decl (ID_Local (Name (string.ofString "s"))) (TYPE_Struct [(TYPE_I 8), (TYPE_I 32)])),(TLE_Global (mk_global (Name (string.ofString "g")) (TYPE_Identified (ID_Local (Name (string.ofString "s")))) false (some (EXP_Struct [((TYPE_I 8), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))), ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)))))])) false false [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [(TYPE_I 32), (TYPE_Pointer none)] false) ([], [[], []]) [] []) [(Name (string.ofString "argc")), (Name (string.ofString "argv"))] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "q"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "g")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0027.ll") (5) (7) (5) (38)))]), (((IId (Name (string.ofString "b"))), (INSTR_Load (TYPE_I 8) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0027.ll") (6) (7) (6) (22)))]), (((IId (Name (string.ofString "c"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_I 8) (EXP_Ident (ID_Local (Name (string.ofString "b")))) (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0027.ll") (7) (7) (7) (23)))])] (((IVoid (0)), (TERM_Br ((TYPE_I 1), (EXP_Ident (ID_Local (Name (string.ofString "c"))))) (Name (string.ofString "z")) (Name (string.ofString "nz")))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0027.ll") (8) (2) (8) (31)))]) none), [(mk_block (Name (string.ofString "z")) [] [] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0027.ll") (10) (2) (10) (11)))]) none), (mk_block (Name (string.ofString "nz")) [] [] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0027.ll") (12) (2) (12) (11)))]) none)])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
/-- The binding of `id` at the head of a type environment is found first. -/
theorem find_head (id : ident) (t : typ) (rest : List (ident × typ)) :
    List.find? (fun a => @decide (id = a.1) (Vellvm.Syntax.AstLib.Ident.eq_dec id a.1)) ((id, t) :: rest) = some (id, t) := by
  simp [List.find?]
/-- Removing the first binding of a key from a list that starts with it. -/
theorem remove_key_head {A B : Type} (eq_dec : ∀ x y : A, Decidable (x = y)) (a : A) (b : B)
    (t : List (A × B)) : remove_key eq_dec a ((a, b) :: t) = t := by
  unfold remove_key
  cases eq_dec a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h
/-- A named type, the first binding of the type environment, converts to its body. -/
theorem typ_to_dtyp_ident_head (id : ident) (t : typ) (rest : List (ident × typ))
    (hb : typ_to_dtyp_base_option rest t = none) :
    typ_to_dtyp ((id, t) :: rest) (TYPE_Identified id) = typ_to_dtyp rest t := by
  rw [typ_to_dtyp]
  split
  · rename_i dt h
    rw [typ_to_dtyp_base_option] at h
    split at h
    · rename_i h2; rw [find_head] at h2; cases h2
    · rename_i h2; rw [find_head] at h2; cases h2; rw [remove_key_head, hb] at h; cases h
  · dsimp only
    split
    · rename_i h2; rw [find_head] at h2; cases h2
    · rename_i h2; rw [find_head] at h2; cases h2; rw [remove_key_head]
/-- `%s` converts to `{i8, i32}`. -/
theorem ty_s : typ_to_dtyp [(ID_Local (Name (string.ofString "s")), TYPE_Struct [TYPE_I 8, TYPE_I 32])] (TYPE_Identified (ID_Local (Name (string.ofString "s"))))
   = DTYPE_Struct false [DTYPE_Base (DTYPE_I 8), DTYPE_Base (DTYPE_I 32)] := by
  rw [typ_to_dtyp_ident_head _ _ _ (by simp [typ_to_dtyp_base_option])]
  simp [typ_to_dtyp, typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0027 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0027)) =
    { m_name := none, m_target := none, m_datalayout := none,
      m_type_defs :=
        [(ID_Local (Name (string.ofString "s")), DTYPE_Struct false [DTYPE_Base (DTYPE_I 8), DTYPE_Base (DTYPE_I 32)])],
      m_globals :=
        [{ g_ident := Name (string.ofString "g"),
            g_typ := DTYPE_Struct false [DTYPE_Base (DTYPE_I 8), DTYPE_Base (DTYPE_I 32)],
            g_constant := false,
            g_exp :=
              some
                (EXP_Struct
                  [(DTYPE_Base (DTYPE_I 8), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))),
                    (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))]),
            g_externally_initialized := false, g_alias := false, g_annotations := [] }],
      m_declarations := [],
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
                        [((IId (Name (string.ofString "q")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "g"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0027.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 38 }]),
                          ((IId (Name (string.ofString "b")),
                              INSTR_Load (DTYPE_Base (DTYPE_I 8))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0027.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 22 }]),
                          ((IId (Name (string.ofString "c")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 8))
                                  (EXP_Ident (ID_Local (Name (string.ofString "b"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))))),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0027.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 23 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "c"))))
                              (Name (string.ofString "z")) (Name (string.ofString "nz"))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0027.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 31 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "z"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0027.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 11 }]),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "nz"), blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0027.ll", start_line := 12,
                                start_col := 2, end_line := 12, end_col := 11 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "argc"), Name (string.ofString "argv")] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0027, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, Vellvm.Utils.ListUtil.map_In, ft_metadata]
  all_goals
    split
    · rename_i dt h
      split at h
      · rename_i h2; rw [find_head] at h2; cases h2
      · rename_i h2; rw [find_head] at h2; cases h2; rw [remove_key_head] at h
        simp [typ_to_dtyp_base_option] at h
    · split
      · rename_i h2; rw [find_head] at h2; cases h2
      · rename_i h2; rw [find_head] at h2; cases h2; rw [remove_key_head]
        simp [typ_to_dtyp, typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 200000 in
/-- **D-0027, Vellvm side**: the padding byte at offset 1 of `@g = global {i8, i32}` is poison in Vellvm, so the branch on the comparison of that byte is UB. -/
theorem obs_D0027 : ObsV (interpreter [string.ofString "todo"] D0027) (.fin {} .ub) := by
  vstep [conv_D0027]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0027

