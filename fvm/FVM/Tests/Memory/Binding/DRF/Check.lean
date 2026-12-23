import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.DRF.Check
import FVM.Tests.Memory.WeakModels.Litmus

/-!
# Fixtures of the DRF tests

A test-support module for the DRF tests. The checks of races and of the DRF fragment on graphs from
lists (`racyChk`, `raceFree_of_check`, `scSync_of_check`, …) are in the library,
`FVM.Libraries.Memory.Binding.DRF.Check` (namespace `FVM.Memory.Binding.DRF`); this namespace exports
them under their old names, so the DRF tests name them unqualified.

* `ScLaws Mo`: C11's sequentially consistent mode has the laws of the DRF-SC theorem.
* `initNa k`: an initialising thread with **plain** writes (`x`, `y`, `z` are `0`, `1`, `2`)
  spawning threads `1` to `k`. The model tests' `init` writes with release, which is outside the
  fragment of the DRF-SC theorem; plain initial writes are ordered before every other event by the
  spawn edges, so they race with nothing.
* `racy11`: the race check with the C++11 release sequence.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

open _root_.FVM.Memory.Binding.DRF (atomicB raceB racyB apartB raceAB racyAB atomicB_iff racyB_iff
  apartB_iff racyAB_iff racyChk raceFree_of_check racy_of_check racyAChk raceFreeA_of_check
  racyA_of_check scB napPairB napB scSyncB scB_iff napPairB_iff napB_iff scSyncB_iff
  scSync_of_check scModes_of_check not_scSync_of_check)

/-! ## C11's sequentially consistent mode has the laws -/

instance : ScLaws Mo where
  sc_atomic m h := by cases m <;> simp_all [ModeClass.sc, ModeClass.atomic]
  sc_rel m h := by cases m <;> simp_all [ModeClass.sc, ModeClass.rel]
  sc_acq m h := by cases m <;> simp_all [ModeClass.sc, ModeClass.acq]

/-- the initialising thread with plain writes of `0` to `x`, `y` and `z`, spawning threads `1` to
`k` -/
def initNa (k : Nat) : List L :=
  [.wr .na 0 0, .wr .na 1 0, .wr .na 2 0] ++ (List.range k).map (.spawn ·.succ)

/-- RC11 with the C++11 release sequence's race check on a graph from lists -/
abbrev racy11 (thr : Thr) (rfL coL : List (Eid × Eid)) : Bool × Bool :=
  racyChk thr rfL coL RC11.rs11

end FVM.Tests.Memory.Binding.DRF
