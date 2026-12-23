import FVM.Tests.Concurrency.Pool.Barrier.DropCount.BarrierAndRun
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Counted
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.EveryRunSync
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.EveryRunUnsync
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.FirstCounting
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.RelaxedFlag
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.RelaxedFlagUnsync

/-!
# Tests of a synchronising drop at a phase whose count an arrival names

Three members of one barrier that is neither strict nor keeps exit order, expecting three: the main
thread (`T1`), its first child `T0` and its second child `T2`. `T1` arrives naming the count `2`
and waits; `T0` writes `x` plainly (`out 1`), then drops; `T2` arrives naming `2` and waits; `T1`
and `T2` then read `x` plainly (`out 2`). The phase completes on `T1`'s and `T2`'s arrivals alone
(`Bar.full`: a named count is met by arrivals only), so it never waits for `T0`, and counts no
member gone: a synchronising drop orders none of its leaves, but the leaves of the first phase it
counts in (`Bar.dropsFrom`, `Graph.barE`; docs: pool, "The barrier object"):
* **The barrier alone** (`BarrierAndRun`): the drop and the named count meet in either order with
  no fault; the phase completes on the arrivals, is named (`Bar.named`), and a leave of it follows
  no drop. With no count named, the phase waits for the drop, and its leaves follow it.
* **One run** (`BarrierAndRun`, `orc []` and `dropAfter`): the drop is logged at phase `0` or `1`,
  the run ends, and both leaves of phase `0` follow no drop; the reads race with the write
  (`FVM.Tests.Memory.Races.Hb`).
* **Every interleaving** (`allRuns`; `EveryRunSync`, `EveryRunUnsync`): every run ends, the drop
  logged at phase `0` or `1`, with a drop of either kind or none.
* **Every interleaving, through a relaxed flag** (`RelaxedFlag`): `T0` sets a flag relaxed after its
  drop (`out 3`), and `T2` waits for it (`Wait.cond`, which logs nothing) and reads it relaxed
  (`out 4`) before it arrives. The drop is then always logged at phase `0`, and every run ends,
  with a drop of either kind (`RelaxedFlagUnsync`).
* **A phase that counts the drop** (`Counted`): with no count named, every run ends with the drop
  logged at phase `0`, and both leaves follow it.
* **The first phase the drop counts in** (`FirstCounting`): `T1` and `T2` arrive again at phase
  `1`, naming no count; phase `1` counts `T0` gone, and its leaves follow the drop logged at phase
  `0` or `1`; and a late drop, logged at a phase whose count is named, first counts at the next.

The language is the barrier toy's (`FVM.Tests.Concurrency.Pool.Barrier.Basic`) with a wait on a
cell, in `Support` with the program, the schedule `dropAfter` and the helpers that read a run.
The enumerations of interleavings take most of the time, so they come in parts that build side by
side (`CONTRIBUTING.md`, "Slow tests come in parts").
-/
