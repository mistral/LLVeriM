import Equiv.Sim.VExamples
import Equiv.Whole.Defs
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

/-! # D-0047, Vellvm side: `malloc` never fails (DIFFERENCES.md)

Program `differences/D-0047.ll`, as a hand-written AST (`D0047`): `main` calls
`malloc(i64 4)` and returns `zext (icmp eq %p, null)`. Vellvm's `malloc` always returns a fresh
block, so `main` returns `i32 0` (`obs_runV_D0047`, as Vellvm in Lean runs it through `runV`). The
LLVM2Lean side and the witness are in `Equiv/Differences/D0047.lean`.
-/

namespace Equiv.Differences.Vellvm.D0047
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def D0047 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [
   (((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil))))), [])] [] [])), []),
   (((IId (Name (string.ofString "n"))), (INSTR_Op (OP_ICmp false icmp.Eq (TYPE_Pointer none) (EXP_Ident (ID_Local (Name (string.ofString "p")))) EXP_Null))), []),
   (((IId (Name (string.ofString "r"))), (INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (TYPE_I 1) (EXP_Ident (ID_Local (Name (string.ofString "n")))) (TYPE_I 32)))), [])]
   (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Ident (ID_Local (Name (string.ofString "r"))))))), []) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
theorem conv_D0047 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0047)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] }],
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
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))),
                                    [])]
                                [] []),
                            []),
                          ((IId (Name (string.ofString "n")),
                              INSTR_Op
                                (OP_ICmp false icmp.Eq (DTYPE_Base DTYPE_Pointer)
                                  (EXP_Ident (ID_Local (Name (string.ofString "p")))) EXP_Null)),
                            []),
                          ((IId (Name (string.ofString "r")),
                              INSTR_Op
                                (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
                                  (EXP_Ident (ID_Local (Name (string.ofString "n")))) (DTYPE_Base (DTYPE_I 32)))),
                            [])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))),
                          []),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0047, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
theorem obs_D0047 : ObsV (interpreter [string.ofString "todo"] D0047) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0047]
  simp only [ObsV_Tau, ObsV_Ret, and_self]
open Vellvm.Syntax.ModuleRefs in
set_option maxRecDepth 10000 in
/-- The same `mcfg` after `link_all` in Vellvm in Lean (`D0047` has no `#N`/`!N` reference). -/
theorem conv_linked_D0047 :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0047] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0047)) := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs D0047) =
    some ([], [[]]) := by simp only [D0047, vstr]; rfl
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs D0047 = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp only [D0047, vstr, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, h0, metadata_defs, attribute_groups, List.map, List.foldl,
    List.filterMap, List.zipWith, Option.getD]
  rfl

set_option maxRecDepth 200000 in
/-- **D-0047, Vellvm side, as Vellvm in Lean runs the file** (`Whole.runV`): `malloc(4)` is never
null, so `main` returns `i32 0`. -/
theorem obs_runV_D0047 : ObsV (Equiv.Whole.runV D0047)
    (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold Equiv.Whole.runV
  vstep [conv_linked_D0047, conv_D0047]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0047
