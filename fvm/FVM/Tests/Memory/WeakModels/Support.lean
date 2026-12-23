import FVM.Tests.Concurrency.Model.Support
import FVM.Libraries.Memory.WeakModels

/-!
# Test support for the weak memory models' tests

* `rc11`, `rc20`, `coh`, `cohLoc`: the library's models at the `Concurrency.Model` tests' labels
  (`Mo`, `L`, `FVM.Tests.Concurrency.Model.Support`): RC11 with either release sequence, coherence
  only and SC per location.
* `G0_rc11`, `G0_rc20`: the `Concurrency.Model` tests' graph `G0` (spawn, join and fences) is
  consistent under RC11 with either release sequence.
* `cohOf11`, `rc20Of11`, `forbid11OfCoh`, `forbid11Of20`: a litmus verdict derived from another
  model's, as `FVM.Tests.Memory.WeakModels.Litmus` explains.
* `mpRA`, `sbRlx`: the two litmus tests that `FVM.Tests.Memory.WeakModels.Litmus` and
  `FVM.Tests.Memory.WeakModels.LitmusSync` both run.
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

abbrev rc11 : Cat Mo Nat Nat Empty := RC11.cat11
abbrev rc20 : Cat Mo Nat Nat Empty := RC11.cat20
abbrev coh : Cat Mo Nat Nat Empty := Coh.cat11
abbrev cohLoc : Cat Mo Nat Nat Empty := Coh.locCat

theorem G0_rc11 : rc11.cons .forbidden G0 := cons_of_check (by decide +kernel) (by decide +kernel)
theorem G0_rc20 : rc20.cons .forbidden G0 := cons_of_check (by decide +kernel) (by decide +kernel)

section Derived
variable {thr : Thr} {src : Sourceless} {coReq : List (Eid × Eid)}

theorem cohOf11 : Allowed src rc11 thr coReq → Allowed src coh thr coReq :=
  fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, (Coh.rc11_iff.mp h4).1⟩

theorem rc20Of11 : Allowed src rc11 thr coReq → Allowed src rc20 thr coReq :=
  fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, RC11.cons20_of_cons11 h4⟩

theorem forbid11OfCoh : ¬ Allowed src coh thr coReq → ¬ Allowed src rc11 thr coReq :=
  fun h a => h (cohOf11 a)

theorem forbid11Of20 : ¬ Allowed src rc20 thr coReq → ¬ Allowed src rc11 thr coReq :=
  fun h a => h (rc20Of11 a)

end Derived

/-- `MP+rel+acq`: the flag written with release and read with acquire. Dat3M: sc, rc11, c11,
rc11-cpp20 FAIL. -/
def mpRA : Thr := [init 2, [.wr .rlx 0 1, .wr .rel 1 1], [.rd .acq 1 1, .rd .rlx 0 0]]

/-- `SB+rlx`: `x := 1; y = 0 ‖ y := 1; x = 0`. Dat3M: sc FAIL, rc11 PASS, c11 PASS,
rc11-cpp20 PASS. -/
def sbRlx : Thr := [init 2, [.wr .rlx 0 1, .rd .rlx 1 0], [.wr .rlx 1 1, .rd .rlx 0 0]]

end FVM.Tests.Memory.WeakModels
