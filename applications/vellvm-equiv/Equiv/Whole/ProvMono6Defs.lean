import Equiv.Whole.F6

/-!
# `ProvMono6`: no `VStep6` from a reached position decreases Vellvm's provenance counter
(definition only)

A named premise of `ArgvSealedStepF6.argvSealed_step'`: a fresh
`alloca`/`malloc`/varargs allocation id (`next_provenance`) must differ from the bottom frame's
varargs block's id (`ArgvSealedF6.mainVa`), which was taken at `@main`'s entry. `ProvGe2` only keeps
fresh ids off `argv`'s (`RelF6.ArgvAid`).

Discharge (`ProvGe2F6.lean`): with `hM : ProvGe2F6.RunProvMono F`,
`fun _ _ _ h => ProvGe2F6.vstep6_mono hM h`. A standalone blob that imports only `Equiv.Whole.F6`,
like `ProvGe2Defs`.
-/

namespace Equiv.Whole.ProvMono6Defs

open Equiv.Whole.RunHypF3 (FTab)
open Equiv.Whole.F6 (Reach6 VStep6)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Named hypothesis: a `VStep6` from a reached position does not decrease Vellvm's provenance
counter.** -/
def ProvMono6 (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x y, Reach6 p F x → VStep6 (Equiv.Corr.lower p) F x y →
    x.st.1.state_provenance.toNat ≤ y.st.1.state_provenance.toNat

end Equiv.Whole.ProvMono6Defs
