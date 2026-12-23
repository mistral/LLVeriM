import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.SCsubRC11`: an SC-consistent graph is RC11-consistent

On the model tests' graph `G0` (spawn, join, release and acquire fences, an SC fence; SC-consistent
by the checker), the inclusion gives RC11-consistency with either release sequence, which the
checker confirms directly (`G0_rc11`, `G0_rc20`); and on store buffering with SC accesses where
both reads see the other thread's write (`sb11`), which SC allows.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

example : rc11.cons .forbidden G0 := rc11_of_sc11 G0_sc
example : rc20.cons .forbidden G0 := rc11_of_sc20 G0_sc

/-- `SB+sc` with both reads seeing the other thread's write. -/
def sb11Thr : Thr := [initNa 2, [.wr .sc 0 1, .rd .sc 1 1], [.wr .sc 1 1, .rd .sc 0 1]]
/-- `sb11`'s reads-from -/
def sb11Rf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨2, 0⟩), (⟨2, 1⟩, ⟨1, 0⟩)]
/-- `sb11`'s coherence -/
def sb11Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]
/-- the graph of `SB+sc` with both reads seeing the other write -/
abbrev sb11 : FVM.Tests.Concurrency.Model.Gr := mkG sb11Thr sb11Rf sb11Co

theorem sb11_wf : sb11.Wf := wfB_iff.mp (by decide +kernel)
theorem sb11_sc : sc.cons .forbidden sb11 := cons_of_check (by decide +kernel) (by decide +kernel)

example : rc11.cons .forbidden sb11 := rc11_of_sc11 sb11_sc

end FVM.Tests.Memory.Binding.DRF
