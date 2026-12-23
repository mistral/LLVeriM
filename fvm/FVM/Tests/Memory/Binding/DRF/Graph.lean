import FVM.Tests.Memory.Binding.DRF.Basic
import FVM.Tests.Memory.Binding.DRF.SCsubRC11

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Graph`: DRF-SC on one graph, and where it stops

Thread `0` writes `0` to `x`, `y`, `z` with plain writes and spawns the test's threads
(`initNa`). Verdicts on outcomes are the model checker's (`FVM.Tests.Memory.WeakModels.Support`:
every reads-from and coherence choice); race-freedom and the fragment are this directory's
checkers (`FVM.Tests.Memory.Binding.DRF.Check`).

* **Inside the fragment, `sc_of_rc11` turns RC11-consistency into SC-consistency**: message
  passing with plain data and an SC flag (`mp`), store buffering (`sb11`) and IRIW (`iriw11`) with
  SC accesses. Their weak outcomes are forbidden by both models (`mpW`, `sbW`, `iriwW`).
* **With plain accesses the same tests race** under SC: the SC-consistent graphs of message
  passing, store buffering and IRIW with plain accesses are racy (`mpNa`, `sbNa`, `iriwNa`), so
  the theorem does not apply; RC11 allows store buffering's weak outcome with plain accesses.
* **Relaxed atomics are outside the fragment** (`sbRlx`): relaxed accesses never race, the store
  buffering graph where both read `0` is RC11-consistent and race-free, and SC forbids it. This is
  why the instance's `monotonic` is not in the fragment.
* **An acquire read is outside the fragment** (`counter`, the counterexample of the module
  docstring): every access atomic, no race, RC11-consistent, and SC forbids the outcome.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (Allowed)

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check scSync_of_check not_scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## Message passing with plain data and an SC flag -/

/-- **DRF-SC on message passing**: race-free and RC11-consistent, so SC-consistent. -/
theorem mp_sc : sc.cons .forbidden mp := sc_of_rc11 rs11_ok mp_wf mp_rc11 mp_sync mp_free

/-- the weak outcome: the flag is seen, the data is not -/
def mpW : Thr := [initNa 2, [.wr .na 0 1, .wr .sc 1 1], [.rd .sc 1 1, .rd .na 0 0]]
example : ¬ Allowed .forbidden rc11 mpW [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden sc mpW [] := forbidden (by decide +kernel)

/-- message passing with a plain flag: its SC graph races -/
def mpNaThr : Thr := [initNa 2, [.wr .na 0 1, .wr .na 1 1], [.rd .na 1 1, .rd .na 0 1]]
/-- the graph of message passing with a plain flag -/
abbrev mpNa : FVM.Tests.Concurrency.Model.Gr := mkG mpNaThr mpRf mpCo
example : sc.cons .forbidden mpNa := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ mpNa.RaceFree RC11.rs11 := racy_of_check (by decide +kernel) (by decide +kernel)

/-! ## Store buffering -/

theorem sb11_rc11 : rc11.cons .forbidden sb11 :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem sb11_sync : sb11.ScSync := scSync_of_check (by decide +kernel)
theorem sb11_free : sb11.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

example : sc.cons .forbidden sb11 := sc_of_rc11 rs11_ok sb11_wf sb11_rc11 sb11_sync sb11_free
example : rc20.cons .forbidden sb11 ↔ sc.cons .forbidden sb11 :=
  rc11_iff_sc rs20_ok sb11_wf sb11_sync (raceFree_of_check (by decide +kernel) (by decide +kernel))

/-- the weak outcome: both reads see `0` -/
def sbW : Thr := [initNa 2, [.wr .sc 0 1, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 0]]
example : ¬ Allowed .forbidden rc11 sbW [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden sc sbW [] := forbidden (by decide +kernel)

/-- store buffering with plain accesses: its SC graph races, and RC11 allows the weak outcome -/
def sbNaThr : Thr := [initNa 2, [.wr .na 0 1, .rd .na 1 1], [.wr .na 1 1, .rd .na 0 1]]
/-- the graph of store buffering with plain accesses -/
abbrev sbNa : FVM.Tests.Concurrency.Model.Gr := mkG sbNaThr sb11Rf sb11Co
example : sc.cons .forbidden sbNa := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ sbNa.RaceFree RC11.rs11 := racy_of_check (by decide +kernel) (by decide +kernel)
/-- store buffering with plain accesses, both reads seeing `0` -/
def sbNaW : Thr := [initNa 2, [.wr .na 0 1, .rd .na 1 0], [.wr .na 1 1, .rd .na 0 0]]
example : Allowed .forbidden rc11 sbNaW [] := allowed (by decide +kernel)

/-! ## IRIW -/

/-- `IRIW+sc` where both readers see both writes -/
def iriw11Thr : Thr :=
  [initNa 4, [.wr .sc 0 1], [.wr .sc 1 1], [.rd .sc 0 1, .rd .sc 1 1], [.rd .sc 1 1, .rd .sc 0 1]]
/-- `iriw11`'s reads-from -/
def iriw11Rf : List (Eid × Eid) :=
  [(⟨3, 0⟩, ⟨1, 0⟩), (⟨3, 1⟩, ⟨2, 0⟩), (⟨4, 0⟩, ⟨2, 0⟩), (⟨4, 1⟩, ⟨1, 0⟩)]
/-- `iriw11`'s coherence -/
def iriw11Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]
/-- the graph of `IRIW+sc` where both readers see both writes -/
abbrev iriw11 : FVM.Tests.Concurrency.Model.Gr := mkG iriw11Thr iriw11Rf iriw11Co

example : sc.cons .forbidden iriw11 :=
  sc_of_rc11 rs11_ok (wfB_iff.mp (by decide +kernel)) (cons_of_check (by decide +kernel)
    (by decide +kernel)) (scSync_of_check (by decide +kernel))
    (raceFree_of_check (by decide +kernel) (by decide +kernel))

/-- the weak outcome: the readers disagree on the order of the writes -/
def iriwW : Thr :=
  [initNa 4, [.wr .sc 0 1], [.wr .sc 1 1], [.rd .sc 0 1, .rd .sc 1 0], [.rd .sc 1 1, .rd .sc 0 0]]
example : ¬ Allowed .forbidden rc11 iriwW [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden sc iriwW [] := forbidden (by decide +kernel)

/-- IRIW with plain accesses: its SC graph races -/
def iriwNaThr : Thr :=
  [initNa 4, [.wr .na 0 1], [.wr .na 1 1], [.rd .na 0 1, .rd .na 1 1], [.rd .na 1 1, .rd .na 0 1]]
example : ¬ (mkG iriwNaThr iriw11Rf iriw11Co : FVM.Tests.Concurrency.Model.Gr).RaceFree RC11.rs11 :=
  racy_of_check (by decide +kernel) (by decide +kernel)

/-! ## Outside the fragment -/

/-- **Store buffering with relaxed accesses**, both reads seeing `0`. -/
def sbRlxThr : Thr := [initNa 2, [.wr .rlx 0 1, .rd .rlx 1 0], [.wr .rlx 1 1, .rd .rlx 0 0]]
/-- both reads read the initial writes -/
def sbRlxRf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]
/-- the graph of store buffering with relaxed accesses -/
abbrev sbRlx : FVM.Tests.Concurrency.Model.Gr := mkG sbRlxThr sbRlxRf sb11Co

theorem sbRlx_rc11 : rc11.cons .forbidden sbRlx :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem sbRlx_free : sbRlx.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem sbRlx_not_sync : ¬ sbRlx.ScSync := not_scSync_of_check (by decide +kernel)
theorem sbRlx_not_sc : ¬ sc.cons .forbidden sbRlx :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- **The counterexample with one acquire read**: thread `1` writes `y := 1`; thread `2` reads
`y = 1` with acquire, then `x = 0`; thread `3` writes `x := 1`, then reads `y = 0`; every other
access SC. -/
def counterThr : Thr :=
  [initNa 3, [.wr .sc 1 1], [.rd .acq 1 1, .rd .sc 0 0], [.wr .sc 0 1, .rd .sc 1 0]]
/-- `counter`'s reads-from -/
def counterRf : List (Eid × Eid) := [(⟨2, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨0, 0⟩), (⟨3, 1⟩, ⟨0, 1⟩)]
/-- `counter`'s coherence -/
def counterCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨3, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩)]
/-- the graph of the counterexample -/
abbrev counter : FVM.Tests.Concurrency.Model.Gr := mkG counterThr counterRf counterCo

theorem counter_rc11 : rc11.cons .forbidden counter :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem counter_rc20 : rc20.cons .forbidden counter :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem counter_free : counter.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem counter_not_sync : ¬ counter.ScSync := not_scSync_of_check (by decide +kernel)
theorem counter_not_sc : ¬ Allowed .forbidden sc counterThr [] := forbidden (by decide +kernel)

end FVM.Tests.Memory.Binding.DRF
