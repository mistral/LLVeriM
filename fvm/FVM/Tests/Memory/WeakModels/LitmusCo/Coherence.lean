import FVM.Tests.Memory.WeakModels.LitmusBase.Coherence

/-!
# The litmus suite: coherence

`CoRR`, `CoWR`, `CoWW`, `CoRW`, and an update reading from a write coherence-after it. Sources,
conventions and credits as in `FVM.Tests.Memory.WeakModels.LitmusCo`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Coherence -/

/-- `CoRR`: `x := 1 ‖ x = 1; x = 0`. Dat3M: sc, rc11, c11, rc11-cpp20 FAIL; SC per location
forbids it. -/
def coRR : Thr := [init 2, [.wr .rlx 0 1], [.rd .rlx 0 1, .rd .rlx 0 0]]

/-- `CoWR`: `x := 1; x = 2 ‖ x := 2`, final `x = 1`. All FAIL. -/
def coWR : Thr := [init 2, [.wr .rlx 0 1, .rd .rlx 0 2], [.wr .rlx 0 2]]
def coWRFin : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨2, 0⟩, ⟨1, 0⟩)]

/-- `CoWW`: `x := 1; x := 2`, final `x = 1`. All FAIL. -/
def coWW : Thr := [init 1, [.wr .rlx 0 1, .wr .rlx 0 2]]
def coWWFin : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨1, 0⟩)]

/-- `CoRW`: `x = 2; x := 1 ‖ x := 2`, final `x = 2`. All FAIL. -/
def coRW : Thr := [init 2, [.rd .rlx 0 2, .wr .rlx 0 1], [.wr .rlx 0 2]]
def coRWFin : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)]

example : ¬ Allowed .forbidden sc coRR [] := forbidden (by decide +kernel)
theorem coRR_coh : ¬ Allowed .forbidden coh coRR [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 coRR [] := forbid11OfCoh coRR_coh
example : ¬ Allowed .forbidden cohLoc coRR [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden sc coWR coWRFin := forbidden (by decide +kernel)
theorem coWR_coh : ¬ Allowed .forbidden coh coWR coWRFin := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 coWR coWRFin := forbid11OfCoh coWR_coh
example : ¬ Allowed .forbidden cohLoc coWR coWRFin := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden sc coWW coWWFin := forbidden (by decide +kernel)
theorem coWW_coh : ¬ Allowed .forbidden coh coWW coWWFin := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 coWW coWWFin := forbid11OfCoh coWW_coh
example : ¬ Allowed .forbidden cohLoc coWW coWWFin := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden sc coRW coRWFin := forbidden (by decide +kernel)
theorem coRW_coh : ¬ Allowed .forbidden coh coRW coRWFin := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 coRW coRWFin := forbid11OfCoh coRW_coh
example : ¬ Allowed .forbidden cohLoc coRW coRWFin := forbidden (by decide +kernel)

-- An update reading from a write coherence-after it: `uFuture` and `uFutureCo`, in
-- `FVM.Tests.Memory.WeakModels.LitmusBase.Coherence`, with `uFuture_coh` and `uFuture_rc11`
example : ¬ Allowed .forbidden sc uFuture uFutureCo := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden cohLoc uFuture uFutureCo := forbidden (by decide +kernel)

end FVM.Tests.Memory.WeakModels
