import Equiv.Whole.ProvGe2F6
import Equiv.Whole.F6Mutations
import Equiv.Ops.MemInvVOnlyExamples

/-!
# Rule 6 for `ProvGe2F6`

* **Instance** (`entry_wild_const`): `wild_const.ll` reaches a `Reach6` position, whose `@main`
  entry meets `two_le_entry`'s and `mainEntry_mono`'s premises (`EntryPinF4`, `VMainEntry`), and the
  entry position's counter is at least `2`. `two_le_a4`: the state right after `build_main_args`
  has counter `2`.
* **Mutation** (`not_two_le_initial`): at Vellvm's `initial_state`, before `argv`'s two
  allocations, the counter is `0`. A run without the entry pin (`EntryPinF4`) can start there, and
  the bound fails.
-/

namespace Equiv.Whole.ProvGe2F6Examples

open Equiv.Whole.ProvGe2F6
open Equiv.Whole.RunHypF3 (FTab VPos VMainEntry)
open Equiv.Whole.GlueF4 (EntryPinF4)
open Equiv.Whole.F6 (Reach6)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance**: on `wild_const.ll`'s run, the entry premises hold and the `@main` entry position
has counter at least `2`. -/
theorem entry_wild_const : ∃ (F : FTab) (x : VPos) (fv : Vellvm.Semantics.DynamicValues.dvalue)
    (a : List (Vellvm.Syntax.DynamicTypes.dtyp × Vellvm.Semantics.DynamicValues.dvalue))
    (s0 : Vellvm.Semantics.InterpretationStack.FusedS) (x0 : VPos),
    Reach6 Equiv.Whole.F6Corpus.wild_constP F x ∧
    VMainEntry (Equiv.Corr.lower Equiv.Whole.F6Corpus.wild_constP) F fv a s0 x0 ∧
    EntryPinF4 (Equiv.Corr.lower Equiv.Whole.F6Corpus.wild_constP) s0 ∧ 2 ≤ pv x0.st := by
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6Mutations.wild_const_reach_bad
  have hR' := hR
  obtain ⟨fv, a, s0, x0, -, hE, -, hP, -⟩ := hR'
  exact ⟨F, x, fv, a, s0, x0, hR, hE, hP,
    Nat.le_trans (two_le_entry hP) (mainEntry_mono hE)⟩

/-- **Instance**: after `build_main_args` (`MemInvVOnlyExamples.a4`) the counter is `2`. -/
theorem two_le_a4 : 2 ≤ Equiv.Ops.MemInvVOnlyExamples.a4.state_provenance.toNat := by
  decide +kernel

/-- **Mutation**: at `initial_state` the counter is `0`, so the bound needs the entry pin. -/
theorem not_two_le_initial :
    ¬ 2 ≤ Vellvm.Semantics.Interfaces.Memory.initial_state.state_provenance.toNat := by
  decide +kernel

end Equiv.Whole.ProvGe2F6Examples
