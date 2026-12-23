import FVM.Tests.Memory.WeakModels.Support

/-!
# The tests the mutants reuse: an update reading from its future

`uFuture`, with its verdicts under the coherence-only model and RC11. Sources, conventions and
credits as in `FVM.Tests.Memory.WeakModels.LitmusBase`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Coherence -/

/-- An update `x: 2 → 3` reads from thread `2`'s write `x := 2`, which is coherence-after the
update. Forbidden: an atomic read-modify-write reads the value last before its own write in the
modification order. With one event per update the update's read and write are one event, so this is
not a from-read cycle; RC11 forbids it by `irrefl ([U] ; eco)` (the update, then `co` to the write,
then `rf` back to the update), and SC per location by its `co ; rf` cycle. -/
def uFuture : Thr := [init 2, [.upd .rlx 0 2 3], [.wr .rlx 0 2]]
/-- the update (`⟨1, 0⟩`) coherence-before the write (`⟨2, 0⟩`) -/
def uFutureCo : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 0⟩)]

theorem uFuture_coh : ¬ Allowed .forbidden coh uFuture uFutureCo := forbidden (by decide +kernel)
theorem uFuture_rc11 : ¬ Allowed .forbidden rc11 uFuture uFutureCo := forbid11OfCoh uFuture_coh

end FVM.Tests.Memory.WeakModels
