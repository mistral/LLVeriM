import Equiv.Whole.ProvMonoRunF6
import Equiv.Ops.MemInvVOnlyExamples

/-!
# Rule 6 for `ProvMonoRunF6`

* **Instance** (`alloca_outTo`, `runProvMono_alloca`): the premise of `runProvMono` /
  `prov_le_of_vrun_outTo` is met by a real `VRun (mcfg_ctx F)` run, for every function table `F`: the
  `alloca ptr, 1` of `argv`'s array (`MemInvVOnlyExamples.avRun`) from Vellvm's `initial_state`
  returns in `a1`. `alloca_strict`: the counter goes from `0` to `1` there, so the bound is not
  an equality.
* **Mutation** (`not_prov_ge_alloca`): on the same run, the reversed bound (the counter does not go
  up) fails, so the conclusion is not trivially true of runs; `ProvMonoF6.not_provMono_reset` is the
  handler-level mutation that `provKeepO` rules out.
-/

namespace Equiv.Whole.ProvMonoF6

open ITree Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.LLVMEvents (Alloca)
open Equiv.Ops.MemInvVOnlyExamples (a1 av avRun)
open Equiv.Sim.VInstr (VRun VRun_mem VRun_ret memE)
open Equiv.Whole.GlueF4 (OutTo)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- `argv`'s `alloca ptr, 1` as a one-event `CFGtop` tree. -/
def allocaT : Vellvm.Semantics.LLVMEvents.CFGtop Vellvm.Semantics.DynamicValues.dvalue :=
  Vis (memE (Alloca Equiv.Ops.ptrT (N.ofNat 1) none)) (fun x => Ret x)

/-- **Instance**: the alloca's `VRun` returns `a1` from `initial_state` (any locals and globals). -/
theorem alloca_outTo (F : Equiv.Whole.RunHypF3.FTab) (rest : (Vellvm.Semantics.Handlers.stack_frame × Vellvm.Semantics.Handlers.stack) ×
    Vellvm.Semantics.Handlers.global_env) :
    OutTo (VRun (Vellvm.Semantics.Denotation.mcfg_ctx F) allocaT
      (Vellvm.Semantics.Interfaces.Memory.initial_state, rest)) {} (Ret ((a1, rest), av)) := by
  rw [allocaT, VRun_mem _ _ _ _ a1 av (by rw [Equiv.Ops.memM_interp_eq_runMemE]; exact congrArg _ avRun), VRun_ret]
  exact .tau (.tau (.tau (.refl _)))

/-- `runProvMono`'s bound on the instance. -/
theorem runProvMono_alloca (F : Equiv.Whole.RunHypF3.FTab) (rest : (Vellvm.Semantics.Handlers.stack_frame × Vellvm.Semantics.Handlers.stack) ×
    Vellvm.Semantics.Handlers.global_env) :
    Equiv.Whole.ProvGe2F6.pv (Vellvm.Semantics.Interfaces.Memory.initial_state, rest) ≤
      Equiv.Whole.ProvGe2F6.pv ((a1, rest) : FusedS) :=
  runProvMono F _ _ _ _ _ (alloca_outTo F rest)

/-- The counter goes up on the instance: `0` before, `1` after. -/
theorem alloca_strict :
    Vellvm.Semantics.Interfaces.Memory.initial_state.state_provenance.toNat < a1.state_provenance.toNat := by
  decide +kernel

/-- **Mutation**: the reversed bound fails on the same run. -/
theorem not_prov_ge_alloca (F : Equiv.Whole.RunHypF3.FTab) (rest : (Vellvm.Semantics.Handlers.stack_frame × Vellvm.Semantics.Handlers.stack) ×
    Vellvm.Semantics.Handlers.global_env) :
    ¬ ∀ (s s' : FusedS) (x : Vellvm.Semantics.DynamicValues.dvalue) (w : Equiv.Out),
      OutTo (VRun (Vellvm.Semantics.Denotation.mcfg_ctx F) allocaT s) w (Ret (s', x)) →
        Equiv.Whole.ProvGe2F6.pv s' ≤ Equiv.Whole.ProvGe2F6.pv s := fun h =>
  absurd (h _ _ _ _ (alloca_outTo F rest)) (Nat.not_le.2 alloca_strict)

end Equiv.Whole.ProvMonoF6
