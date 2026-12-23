import Equiv.Sim.VExamplesDiv

/-!
# The Vellvm side of D-0035

`differences/D-0035.ll`: `define i32 @main() mustprogress { entry: br label %h  h: br label %h }`.
Vellvm has no rule for `mustprogress` (`FNATTR_Mustprogress` occurs only in the syntax), so the
interpreter runs the cycle for ever: the program **diverges silently**, `ObsV … (.div _)`, where
LLVM2Lean gives UB (`Equiv/Differences/D0035.lean`). `D0035` is `differences/D-0035.ll`
(from `vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax.

**Proof.** As `obs_infloop` (`Equiv/Sim/VExamplesDiv.lean`): `obs_main0_div`
(`Equiv/Sim/VVarargs.lean`) with one block step per round, `entry` then `h` for ever; each block has
no phi and no code and ends in `br label %h` (`VRun_block`, `VRun_term_br1`). The attribute list
`[FNATTR_Mustprogress]` is not read by any premise. `ObsV.unique` then excludes every finite
observation (`D0035_not_fin`), in particular the UB that LLVM2Lean gives.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0035
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0035.ll`. -/
def D0035 : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [FNATTR_Mustprogress] []) [] ((mk_block (Name (string.ofString "entry")) [] [] (((IVoid (0)), (TERM_Br_1 (Name (string.ofString "h")))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0035.ll") (6) (2) (6) (13)))]) none), [(mk_block (Name (string.ofString "h")) [] [] (((IVoid (1)), (TERM_Br_1 (Name (string.ofString "h")))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0035.ll") (8) (2) (8) (13)))]) none)])))]

/-- Its entry block. -/
def bEntry : block dtyp :=
  { blk_id := Name (string.ofString "entry"), blk_phis := [], blk_code := [],
    blk_term := ((IVoid 0, TERM_Br_1 (Name (string.ofString "h"))),
      [METADATA_File_info { filename := string.ofString "equiv/differences/D-0035.ll", start_line := 6, start_col := 2, end_line := 6, end_col := 13 }]), blk_comments := none }
/-- Its cycle `h`. -/
def bH : block dtyp :=
  { blk_id := Name (string.ofString "h"), blk_phis := [], blk_code := [],
    blk_term := ((IVoid 1, TERM_Br_1 (Name (string.ofString "h"))),
      [METADATA_File_info { filename := string.ofString "equiv/differences/D-0035.ll", start_line := 8, start_col := 2, end_line := 8, end_col := 13 }]), blk_comments := none }
/-- Its `@main`, `mustprogress`. -/
def dMain : definition dtyp (cfg dtyp) :=
  { df_prototype :=
      { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
        dc_param_attrs := ([], []), dc_attrs := [FNATTR_Mustprogress], dc_annotations := [] },
    df_args := [],
    df_instrs := { init := Name (string.ofString "entry"), blks := [bEntry, bH], args := [] } }

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0035 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0035)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations := [], m_definitions := [dMain] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0035, dMain, bEntry, bH, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_metadata]

/-- The current block of round `i`: `entry`, then `h` for ever. -/
def src (i : Nat) : block_id := Nat.casesOn i (Name (string.ofString "entry")) (fun _ => Name (string.ofString "h"))
/-- The predecessor of round `i`. -/
def frm (i : Nat) : block_id := Nat.casesOn i (Name (string.ofString "entry")) src

/-- **D-0035, Vellvm side**: the `mustprogress` silent cycle diverges silently in Vellvm (no
output at any depth), where LLVM2Lean gives UB. -/
theorem obs_D0035 : ObsV (interpreter [string.ofString "todo"] D0035) (.div fun _ => .ok {}) := by
  refine obs_main0_div D0035 _ dMain conv_D0035 rfl rfl rfl rfl (by decide) rfl rfl rfl
    frm src (fun i => Nat.casesOn i bEntry (fun _ => bH)) rfl rfl (fun _ => rfl) ?_ ?_
  · intro i; cases i <;> simp only [src, dMain, bEntry, bH, vstr, vfind] <;> rfl
  · intro s0 va
    refine ⟨fun _ => s0, rfl, fun r i k => ?_⟩
    cases i <;>
    · refine (VRun_block r _ _ _ k s0 [] (locals s0) rfl rfl).trans (.of_eq ?_)
      rw [withLocals_locals]; exact VRun_term_br1 r _ _ _ k s0

/-- Non-vacuity: Vellvm has no finite observation of D-0035, in particular not LLVM2Lean's UB. -/
theorem D0035_not_fin (o : Out) (e : End dvalue) :
    ¬ ObsV (interpreter [string.ofString "todo"] D0035) (.fin o e) := fun h =>
  nomatch ObsV.unique h obs_D0035

end Equiv.Differences.Vellvm.D0035
