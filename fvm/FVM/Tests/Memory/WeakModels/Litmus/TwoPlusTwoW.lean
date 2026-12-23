import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: 2+2W

`2+2W+rlx`. Sources, conventions and credits as in `FVM.Tests.Memory.WeakModels.Litmus`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## 2+2W -/

/-- `2+2W+rlx`: `x := 1; y := 2 ‖ y := 1; x := 2`, final `x = 1 ∧ y = 1` (each `:= 1` last in
coherence). Dat3M: sc FAIL, rc11 PASS, c11 PASS, rc11-cpp20 PASS. -/
def w22 : Thr := [init 2, [.wr .rlx 0 1, .wr .rlx 1 2], [.wr .rlx 1 1, .wr .rlx 0 2]]

/-- final values: `x := 1` (`⟨1, 0⟩`) and `y := 1` (`⟨2, 0⟩`) are coherence-last -/
def w22Fin : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)]

example : ¬ Allowed .forbidden sc w22 w22Fin := forbidden (by decide +kernel)
theorem w22_rc11 : Allowed .forbidden rc11 w22 w22Fin := allowed (by decide +kernel)
example : Allowed .forbidden rc20 w22 w22Fin := rc20Of11 w22_rc11
example : Allowed .forbidden coh w22 w22Fin := cohOf11 w22_rc11

end FVM.Tests.Memory.WeakModels
