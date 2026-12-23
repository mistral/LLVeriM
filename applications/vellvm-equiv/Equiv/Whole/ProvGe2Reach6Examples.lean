import Equiv.Whole.ProvMonoRunF6
import Equiv.Whole.F6Mutations

/-!
# Rule 6 for `ProvGe2F6.provGe2_reach6` (the premise-free close)

* **Instance** (`provGe2_wild_const`): `wild_const.ll` reaches a `Reach6` position past `@main`'s
  entry (after its `inttoptr` step, `F6Mutations.wild_const_reach_bad`), and `provGe2_reach6` gives
  counter at least `2` there. The premise `Reach6` is met at a real run of a real module, at a
  position that is not the entry.
* **Mutation** (`not_provGe2_without_reach6`): drop `Reach6`. The same position with its memory
  state replaced by Vellvm's `initial_state` (before `argv`'s two allocations) has counter `0`, so
  `2 ≤ x.st.1.state_provenance.toNat` does not hold of every `VPos`.
-/

namespace Equiv.Whole.ProvGe2Reach6Examples

open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance**: a `Reach6` position of `wild_const.ll` past `@main`'s entry has counter at least
`2`, by the premise-free `provGe2_reach6`. -/
theorem provGe2_wild_const : ∃ (F : FTab) (x : VPos),
    Reach6 Equiv.Whole.F6Corpus.wild_constP F x ∧ 2 ≤ x.st.1.state_provenance.toNat := by
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6Mutations.wild_const_reach_bad
  exact ⟨F, x, hR, Equiv.Whole.ProvGe2F6.provGe2_reach6 _ F x hR⟩

/-- **Mutation**: without `Reach6` the bound fails: a position whose memory state is Vellvm's
`initial_state` has counter `0`. -/
theorem not_provGe2_without_reach6 :
    ¬ ∀ (x : VPos), 2 ≤ x.st.1.state_provenance.toNat := fun h => by
  obtain ⟨F, x, -, -⟩ := Equiv.Whole.F6Mutations.wild_const_reach_bad
  have h0 := h { x with st := (initial_state, x.st.2) }
  have : initial_state.state_provenance.toNat = 0 := by decide +kernel
  simp only [this] at h0
  omega

end Equiv.Whole.ProvGe2Reach6Examples
