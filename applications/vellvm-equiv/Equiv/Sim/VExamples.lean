import Equiv.Sim.VTactic
import Equiv.Obs

/-!
# Symbolic execution of concrete programs

The observation of Vellvm's tree for the programs, by `vstep`
(`Equiv/Sim/VTactic.lean`) and `ObsV_Tau`/`ObsV_Ret`: no kernel evaluation of the tree.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim
set_option autoImplicit false

namespace Equiv.Sim.Examples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `define i32 @main() { ret i32 42 }` (`ret42`). -/
def ret1 : Vellvm.Semantics.TopLevel.ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := raw_id.Name (string.ofString "main"),
                       dc_type := typ.TYPE_Function (typ.TYPE_I 32) [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({ blk_id := raw_id.Anon 0, blk_phis := [], blk_code := [],
                     blk_term := ((instr_id.IVoid 0, terminator.TERM_Ret (typ.TYPE_I 32,
                        exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D2 Decimal.uint.Nil)))))), []),
                     blk_comments := none }, []) }]


open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
/-- Its converted `mcfg`. -/
theorem conv_ret1 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS ret1)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [], blk_code := [],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32),
                                EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2.D4)))),
                          []),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, ret1, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp]

/-- **ret42**: Vellvm's run of `ret i32 42` returns `i32 42`, with no output. -/
theorem obs_ret1 : ObsV (interpreter [] ret1) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  vstep [conv_ret1]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `obs_ret1` again, through `vstep`'s step-bound form (non-vacuity check of the syntax). -/
example : ObsV (interpreter [] ret1) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  vstep (maxSteps := 2000000) [conv_ret1]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `i32`. -/
def i32 : typ := typ.TYPE_I 32
/-- A local identifier. -/
def loc (s : String) : exp typ := exp.EXP_Ident (ident.ID_Local (raw_id.Name (string.ofString s)))

/-- `loop10`: the sum of `0..9` by a `phi` loop. -/
def loop10 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := raw_id.Name (string.ofString "main"),
                       dc_type := typ.TYPE_Function i32 [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({ blk_id := raw_id.Name (string.ofString "entry"), blk_phis := [], blk_code := [],
                     blk_term := ((instr_id.IVoid 0, terminator.TERM_Br_1 (raw_id.Name (string.ofString "loop"))), []),
                     blk_comments := none },
       [{ blk_id := raw_id.Name (string.ofString "loop"),
          blk_phis := [
            ((raw_id.Name (string.ofString "i"), phi.Phi [] i32 [(raw_id.Name (string.ofString "entry"), exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))), (raw_id.Name (string.ofString "loop"), loc "i1")]), []),
            ((raw_id.Name (string.ofString "s"), phi.Phi [] i32 [(raw_id.Name (string.ofString "entry"), exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))), (raw_id.Name (string.ofString "loop"), loc "s1")]), [])],
          blk_code := [
            ((instr_id.IId (raw_id.Name (string.ofString "s1")), instr.INSTR_Op (exp.OP_IBinop (ibinop.Add false false) i32 (loc "s") (loc "i"))), []),
            ((instr_id.IId (raw_id.Name (string.ofString "i1")), instr.INSTR_Op (exp.OP_IBinop (ibinop.Add false false) i32 (loc "i") (exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))))), []),
            ((instr_id.IId (raw_id.Name (string.ofString "c")), instr.INSTR_Op (exp.OP_ICmp false icmp.Slt i32 (loc "i1") (exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D0 Decimal.uint.Nil))))))), [])],
          blk_term := ((instr_id.IVoid 1, terminator.TERM_Br (typ.TYPE_I 1, loc "c") (raw_id.Name (string.ofString "loop")) (raw_id.Name (string.ofString "exit"))), []),
          blk_comments := none },
        { blk_id := raw_id.Name (string.ofString "exit"), blk_phis := [], blk_code := [],
          blk_term := ((instr_id.IVoid 2, terminator.TERM_Ret (i32, loc "s1")), []),
          blk_comments := none }]) }]


/-- Its converted `mcfg`. -/
theorem conv_loop10 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS loop10)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{ df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [], blk_code := [],
                      blk_term := ((IVoid 0, TERM_Br_1 (Name (string.ofString "loop"))), []), blk_comments := none },
                    { blk_id := Name (string.ofString "loop"),
                      blk_phis :=
                        [((Name (string.ofString "i"), Phi [] (DTYPE_Base (DTYPE_I 32))
                                [(Name (string.ofString "entry"), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                  (Name (string.ofString "loop"), EXP_Ident (ID_Local (Name (string.ofString "i1"))))]), []),
                          ((Name (string.ofString "s"), Phi [] (DTYPE_Base (DTYPE_I 32))
                                [(Name (string.ofString "entry"), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))),
                                  (Name (string.ofString "loop"), EXP_Ident (ID_Local (Name (string.ofString "s1"))))]), [])],
                      blk_code :=
                        [((IId (Name (string.ofString "s1")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string.ofString "s")))) (EXP_Ident (ID_Local (Name (string.ofString "i")))))), []),
                          ((IId (Name (string.ofString "i1")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string.ofString "i"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), []),
                          ((IId (Name (string.ofString "c")), INSTR_Op (OP_ICmp false Slt (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string.ofString "i1"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D1))))), [])],
                      blk_term := ((IVoid 1, TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string.ofString "c")))) (Name (string.ofString "loop")) (Name (string.ofString "exit"))), []),
                      blk_comments := none },
                    { blk_id := Name (string.ofString "exit"), blk_phis := [], blk_code := [],
                      blk_term := ((IVoid 2, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "s1"))))), []),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, loop10, i32, loc, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
/-- `loop10` returns 45, after 517 `Tau`s. -/
theorem obs_loop10 : ObsV (interpreter [] loop10) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 45)))) := by
  vstep [conv_loop10]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- A named identifier. -/
def nm (s : String) : raw_id := raw_id.Name (string.ofString s)
/-- A decimal integer literal. -/
def int (d : Decimal.uint) : exp typ := exp.EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos d))

/-- `call1`: `@main` calls `@f(21)`, which returns `21 * 2`. -/
def call1 : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "f", dc_type := typ.TYPE_Function i32 [i32] false,
                       dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
     df_args := [nm "x"],
     df_instrs := ({ blk_id := nm "entry", blk_phis := [],
                     blk_code := [((instr_id.IId (nm "y"), instr.INSTR_Op (exp.OP_IBinop (ibinop.Mul false false) i32 (loc "x") (int (Decimal.uint.D2 Decimal.uint.Nil)))), [])],
                     blk_term := ((instr_id.IVoid 0, terminator.TERM_Ret (i32, loc "y")), []),
                     blk_comments := none }, []) },
  toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := nm "main", dc_type := typ.TYPE_Function i32 [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({ blk_id := nm "entry", blk_phis := [],
                     blk_code := [((instr_id.IId (nm "r"), instr.INSTR_Call (i32, exp.EXP_Ident (ident.ID_Global (nm "f")))
                        [((i32, int (Decimal.uint.D2 (Decimal.uint.D1 Decimal.uint.Nil))), [])] [] []), [])],
                     blk_term := ((instr_id.IVoid 1, terminator.TERM_Ret (i32, loc "r")), []),
                     blk_comments := none }, []) }]

/-- Its converted `mcfg`. -/
theorem conv_call1 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS call1)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{ df_prototype :=
              { dc_name := Name (string.ofString "f"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "x")],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "y")),
                              INSTR_Op (OP_IBinop (ibinop.Mul false false) (DTYPE_Base (DTYPE_I 32))
                                  (EXP_Ident (ID_Local (Name (string.ofString "x"))))
                                  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2))))), [])],
                      blk_term := ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "y"))))), []),
                      blk_comments := none }],
                args := [Name (string.ofString "x")] } },
          { df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "r")),
                              INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string.ofString "f"))))
                                [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1.D2))), [])]
                                [] []), [])],
                      blk_term := ((IVoid 1, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string.ofString "r"))))), []),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, call1, nm, int, i32, loc, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of, ft_exp]

set_option maxRecDepth 200000 in
/-- `call1` returns 42, after 80 `Tau`s. -/
theorem obs_call1 : ObsV (interpreter [] call1) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  vstep [conv_call1]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Sim.Examples
