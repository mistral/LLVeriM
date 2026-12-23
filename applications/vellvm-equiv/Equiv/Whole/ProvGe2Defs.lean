import Equiv.Whole.F6

/-!
# `ProvGe2`: Vellvm's provenance counter is at least `2` along `Reach6` (definition only)

One definition, shared by its consumers through an identical blob (the `MemPtrsF6Defs` pattern):
`OtherIntrF6` (`malloc_step6`'s `hna`),
`ArgvSealedF6.argvSealed_step` (fresh `alloca`/`malloc` ids are not `argv`'s),
and the discharge `ProvGe2F6.provGe2_reach6 : ∀ p F, ProvGe2 p F`, with no premises
(`provGe2_of_run` in `ProvGe2F6.lean` with `runProvMono` in `ProvMonoRunF6.lean`). This file
imports only modules.

`build_main_args` takes allocation ids `1` and `2` (`argv`'s array and string, `RelF6.ArgvAid`)
before `@main` runs, and no step decreases the counter, so at every `Reach6` position the next
allocation id is above `argv`'s. A fact about Vellvm's run alone.
-/

namespace Equiv.Whole.ProvGe2Defs

open Equiv.Whole.RunHypF3 (FTab)
open Equiv.Whole.F6 (Reach6)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Named hypothesis: Vellvm's provenance counter is at least `2` on `p`'s run.** -/
def ProvGe2 (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x, Reach6 p F x → 2 ≤ x.st.1.state_provenance.toNat

end Equiv.Whole.ProvGe2Defs
