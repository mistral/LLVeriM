import FVM.Libraries.Concurrency.Model.Extension.Extend
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Extension.Extend`

On `G0` (the model tests' graph with spawn, join and fences: thread `0` initialises `x`, spawns
threads `1` and `2`, joins both, and reads `x := 1` written by thread `1`), SC with initial values
accepts the graph (`pre_of_forbidden`), every location has a source (`exists_readSrc`), and a new
read by thread `0` from it, or a new write, keeps the graph consistent (`snoc_pre`). Thread `1` is
joined in `G0`, so it cannot be extended that way: `join 1` would follow its new event.
-/

namespace FVM.Tests.Concurrency.Model.Extension.Extend

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model

/-- SC with initial values `0`, at the model tests' labels. -/
abbrev scI : SplitModel Mo Nat Nat Empty := SC.splitInit fun _ => 0

theorem G0_pre : scI.pre G0 := SC.pre_of_forbidden G0_sc

/-- Thread `0` joins no thread `0`. -/
theorem G0_live0 : ∀ a, G0.lab a ≠ some (.join 0) := by
  intro a ha
  have hm := mem_of_lab ha
  have hev : a ∈ G0.events := (mem_events a).mpr hm
  have : ∀ e ∈ G0.events, G0.lab e ≠ some (.join 0) := by decide
  exact this a hev ha

/-- **A read of `x` by thread `0` from its source extends `G0` consistently.** -/
example : ∃ v src, (G0.snoc 0 (.rd .sc 0 v) src).Wf ∧ scI.pre (G0.snoc 0 (.rd .sc 0 v) src) :=
  let ⟨v, src, h⟩ := exists_readSrc (fun _ => 0) G0_wf 0
  ⟨v, src, snoc_pre G0_wf G0_pre G0_live0 (ExtOk.read (m := .sc) h)⟩

/-- **So does a write of `y` by thread `0`.** -/
example : (G0.snoc 0 (.wr .rlx 1 5) none).Wf ∧ scI.pre (G0.snoc 0 (.wr .rlx 1 5) none) :=
  snoc_pre G0_wf G0_pre G0_live0 (ExtOk.write (init := fun _ => 0) Mo.rlx 1 5)

/-- Thread `1` is joined in `G0`: the join condition of `snoc_pre` fails for it. -/
example : G0.lab ⟨0, 3⟩ = some (.join 1) := rfl

end FVM.Tests.Concurrency.Model.Extension.Extend
