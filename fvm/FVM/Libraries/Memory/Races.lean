import FVM.Libraries.Memory.Races.Hb
import FVM.Libraries.Memory.Races.Clock

/-!
# Races along a run

The clock pass (docs: races along a run): an executable happens-before over a pool run's events,
computed one event at a time, and the races it finds, for a language that judges its runs in order
and must decide at each access whether a conflicting access happens before it. It is tested, not
proved: no theorem relates it to a graph model's happens-before. The library imports the pool's
events (`FVM.Libraries.Concurrency.Pool.Basic`) and the models' mode classifiers
(`FVM.Libraries.Concurrency.Model.Modes`), and the core never imports it.

* `Hb`: clocks `VClock`, a thread's part `HbThr` (`HbThr.acquire`, `HbThr.fence`,
  `HbThr.release`), the pass `HbRun.step` over `HbCfg` (overlap, exact location, barrier phases,
  and the language's readings of acting together, of releases in a thread and of fences),
  the accesses `hbAccs` (`HbRec`, `HbRec.hb`, `HbRec.races`) and the races `hbPairs`.
* `Clock`: the laws of the pass: what `VClock.set` and `VClock.join` do to each thread's count
  (`VClock.get_set`, `VClock.le_get_join_left`, `VClock.le_get_join_right`, `VClock.join_nil`),
  that the pass's
  accesses are in position order (`hbAccs_pairwise`), and that records racing with nothing can be
  dropped (`hbPairs_filter`).

Everything is in the namespace `FVM.Memory.Races`, except `Lab.acc?`, which extends the labels of
`Concurrency.Graph` and keeps their namespace `FVM.Concurrency`.
-/
