import Equiv.Sim.VExamples
import Equiv.Sim.VVarargs
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr
set_option autoImplicit false

/-!
# A diverging program

Non-vacuity of `ObsV_div_of_blocks`/`obs_main0_div` (`Equiv/Sim/VCfg.lean`,
`Equiv/Sim/VVarargs.lean`) on a real program: the corpus's `infinite_loop.ll`, whose Vellvm tree
is shown to diverge silently. `ObsV.unique` then excludes any finite observation of it, and
excludes divergence of the terminating `loop10`.
-/

namespace Equiv.Sim.Examples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `define void @main() { entry: br label %loop  loop: br label %loop }`
(`../../llvm2lean/corpus/stage1/expanded/infinite_loop.ll`). -/
def infloop : ll_toplevel_entities :=
 [toplevel_entity.TLE_Definition
   { df_prototype := { dc_name := raw_id.Name (string.ofString "main"),
                       dc_type := typ.TYPE_Function typ.TYPE_Void [] false,
                       dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
     df_args := [],
     df_instrs := ({ blk_id := raw_id.Name (string.ofString "entry"), blk_phis := [], blk_code := [],
                     blk_term := ((instr_id.IVoid 0, terminator.TERM_Br_1 (raw_id.Name (string.ofString "loop"))), []),
                     blk_comments := none },
       [{ blk_id := raw_id.Name (string.ofString "loop"), blk_phis := [], blk_code := [],
          blk_term := ((instr_id.IVoid 1, terminator.TERM_Br_1 (raw_id.Name (string.ofString "loop"))), []),
          blk_comments := none }]) }]

/-- `infloop`'s entry block. -/
def infEntry : block dtyp :=
  { blk_id := Name (string.ofString "entry"), blk_phis := [], blk_code := [],
    blk_term := ((IVoid 0, TERM_Br_1 (Name (string.ofString "loop"))), []), blk_comments := none }
/-- `infloop`'s loop block. -/
def infLoop : block dtyp :=
  { blk_id := Name (string.ofString "loop"), blk_phis := [], blk_code := [],
    blk_term := ((IVoid 1, TERM_Br_1 (Name (string.ofString "loop"))), []), blk_comments := none }
/-- `infloop`'s `@main`. -/
def infMain : definition dtyp (cfg dtyp) :=
  { df_prototype :=
      { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
        dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
    df_args := [],
    df_instrs := { init := Name (string.ofString "entry"), blks := [infEntry, infLoop], args := [] } }

/-- Its converted `mcfg`. -/
theorem conv_infloop : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS infloop)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions := [infMain] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, infloop, infMain, infEntry, infLoop, defines_decl, flip, decl_defined_in,
    mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp, typ_to_dtyp_base_option,
    cfg_of_definition, init_of_definition, annotate_indirectbr, Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of, declarations_of, globals_of, type_defs_of]

/-- The current block of round `i`: `entry`, then `loop` for ever. -/
def infSrc (i : Nat) : block_id := Nat.casesOn i (Name (string.ofString "entry")) (fun _ => Name (string.ofString "loop"))
/-- The predecessor of round `i`: `entry` (the graph's entry), then the previous round's block. -/
def infFrom (i : Nat) : block_id := Nat.casesOn i (Name (string.ofString "entry")) infSrc

/-- **An infinite loop diverges** in Vellvm: `infloop`'s tree is an infinite sequence of `Tau`s,
`ObsV … (.div _)`, obtained from `obs_main0_div` with one block step per round (no phi, no
code, `br label %loop`). `infloop`'s `@main` is `void`, while Vellvm's `interpreter` calls it at
`i32` (`interpreter_main_entry`). This is Vellvm's own behaviour and harmless here, since the
program never returns. -/
theorem obs_infloop : ObsV (interpreter [string.ofString "todo"] infloop) (.div fun _ => .ok {}) := by
  refine obs_main0_div infloop _ infMain conv_infloop rfl rfl rfl rfl (by decide) rfl rfl rfl
    infFrom infSrc (fun i => Nat.casesOn i infEntry (fun _ => infLoop)) rfl rfl (fun _ => rfl) ?_ ?_
  · intro i; cases i <;> simp only [infSrc, infMain, infEntry, infLoop, vstr, vfind] <;> rfl
  · intro s0 va
    refine ⟨fun _ => s0, rfl, fun r i k => ?_⟩
    cases i <;>
    · refine (VRun_block r _ _ _ k s0 [] (locals s0) rfl rfl).trans (.of_eq ?_)
      rw [withLocals_locals]; exact VRun_term_br1 r _ _ _ k s0

/-- Non-vacuity: by `ObsV.unique`, `infloop` has no finite observation; the divergence of
`obs_infloop` is the only one. (A mutation test is not needed: a terminating program such as
`loop10` has a `.fin` observation, so `ObsV.unique` rules out `.div` for it.) -/
theorem infloop_not_fin (o : Out) (e : End dvalue) :
    ¬ ObsV (interpreter [string.ofString "todo"] infloop) (.fin o e) := fun h =>
  nomatch ObsV.unique h obs_infloop

/-- Conversely, the terminating `loop10` does not diverge (`ObsV.unique` with `obs_loop10`). -/
theorem loop10_not_div (d : Nat → Except Scope Out) : ¬ ObsV (interpreter [] loop10) (.div d) := fun h =>
  nomatch ObsV.unique h obs_loop10

end Equiv.Sim.Examples
