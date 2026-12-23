import Equiv.Whole.PlainActsReach
import Equiv.Whole.StartLinkStepEnvKit
import Equiv.Whole.StartLinkStepMem

/-!
# `ActsReachU_stmt` and `AccessFree4_stmt` from the plain-activation walk

The class-level statements at `stepSim_stmt`'s binders, from the `Hyp`-free cores of
`PlainActsReach` (`plainActs_reach_coreF`, `accessFree4_coreF`):

* `actsReachU_of_fnStep`: the kit's `StartLinkStepEnvKit.ActsReachU_stmt` (`StartLinkStepEnv.Hyp`,
  oracle `oU m lm file o`);
* `AccessFree4_stmt` (verbatim, `Hyp := StartLinkStepMem.Hyp`, any oracle
  `o'`) and `accessFree4_of_fnStep`.

`actsReachU` and `accessFree4` are proved outright; the `…_of_fnStep` forms, which take the
`fnStep` arm as a premise, are kept for reference. Only `inF4`, `corr` and `start` of `Hyp` are
used.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Whole (ReachL startL)

/-- The `fnStep` arm at every F4 module in `CorrP` (`fnStepPF_of_ctx`). -/
def FnStepPF_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m →
    FnStepPF m

/-- **`ActsReachU_stmt`**, given the `fnStep` arm. -/
theorem actsReachU_of_fnStep (hF : FnStepPF_stmt) :
    Equiv.Whole.StartLinkStepEnvKit.ActsReachU_stmt := by
  intro p m lm file f args o h x hx
  exact plainActs_reach_coreF h.inF4 h.corr (hF p m h.inF4 h.corr) h.start _ x hx

/-- **AccessFree4**: every unlinked `ReachL` configuration of an F4 instance is access-free, at any
oracle (`RoomU` chain, `Hyp := StartLinkStepMem.Hyp`). -/
def AccessFree4_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o →
  ∀ (o' : Orc) x, ReachL m f args o' x → x.2.accessFree = true

/-- **`AccessFree4_stmt`**, given the `fnStep` arm. -/
theorem accessFree4_of_fnStep (hF : FnStepPF_stmt) : AccessFree4_stmt := by
  intro p m lm file f args o h o' x hx
  exact accessFree4_coreF h.inF4 h.corr (hF p m h.inF4 h.corr) h.start o' x hx

/-- **The `fnStep` arm at every F4 module in `CorrP`.** -/
theorem fnStepPF_stmt : FnStepPF_stmt := fun _ _ hp hc => fnStepPF_of_ctx hp hc

/-- **`ActsReachU_stmt`** (`StartLinkStepEnvKit`): plain activations at every reached unlinked
configuration. -/
theorem actsReachU : Equiv.Whole.StartLinkStepEnvKit.ActsReachU_stmt :=
  actsReachU_of_fnStep fnStepPF_stmt

/-- **`AccessFree4_stmt`**: access-free at every unlinked `ReachL` configuration, at any oracle. -/
theorem accessFree4 : AccessFree4_stmt :=
  accessFree4_of_fnStep fnStepPF_stmt

end Equiv.Whole.PlainActs
