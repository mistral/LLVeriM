import Equiv.Whole.EntryF6VEntry
import Equiv.Whole.EntryF6Examples

/-! # Rule-6 instance of `EntryF6Ptr.VEntry6Stmt`

`vEntry6_PB`: `vEntry6` at `entry_f4_ptrinit.ll` (`@p = global ptr @g`), an `InF6` program with a
correspondence (`corrP_PB`) where `ModF4` fails (`not_modF4_PB`). The entry pins
`entryPin4_F6`/`genvPin_F6` and `globInitPtr6_of_F6` are therefore exercised at a real pointer
initialiser, which the F4 route (`interpreter_main_entry_F4_pre`) cannot reach. -/

namespace Equiv.Whole.EntryF6VEntryExamples

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
open Equiv.Sim.VMainF1
open Equiv.Ops Equiv.Ops.HeapEntry Equiv.Ops.MemInvInitF4
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
open Equiv.Whole.GlueF1 (FunTable)
open Equiv.Whole.GlueF4 (LibTable EntryPin4 GenvPin)
open Equiv.Ops.MemInvInitF4ModExamples

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `@main` of `entry_f4_ptrinit.ll`. -/
def mainPB : definition dtyp (cfg dtyp) := (Equiv.Corr.lower PB).m_definitions[0]!

theorem mainPB_len : 0 < (Equiv.Corr.lower PB).m_definitions.length := by decide +kernel

theorem mainPB_mem : mainPB ∈ (Equiv.Corr.lower PB).m_definitions := by
  unfold mainPB
  rw [getElem!_pos _ 0 mainPB_len]
  exact List.getElem_mem _

theorem mainPB_name : dc_name (df_prototype mainPB) = Name (string.ofString "main") := by
  decide +kernel

/-- **Instance**: Vellvm's `@main` entry at F6 on the pointer-global probe, where `ModF4` fails. -/
theorem vEntry6_PB :
    (∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
      TauTo (Equiv.Whole.runV PB)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      lookup_defn fv F = some (denote_function mainPB) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower PB) s0 ∧
      FunTable (Equiv.Corr.lower PB) F s0.2.2 ∧ LibTable (Equiv.Corr.lower PB) F s0.2.2 ∧
      EntryPin4 (Equiv.Corr.lower PB) s0 ∧ GenvPin (Equiv.Corr.lower PB) s0) ∧
    ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB :=
  ⟨Equiv.Whole.EntryF6VEntry.vEntry6 PB mB Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB mainPB
    mainPB_mem mainPB_name, not_modF4_PB⟩

end Equiv.Whole.EntryF6VEntryExamples
