import FVM.Tests.Memory.Races.HbEveryRun.Named0
import FVM.Tests.Memory.Races.HbEveryRun.NamedByOne0
import FVM.Tests.Memory.Races.HbEveryRun.Named1
import FVM.Tests.Memory.Races.HbEveryRun.RelaxedFlag0
import FVM.Tests.Memory.Races.HbEveryRun.RelaxedFlag10
import FVM.Tests.Memory.Races.HbEveryRun.RelaxedFlag11
import FVM.Tests.Memory.Races.HbEveryRun.Counted
import FVM.Tests.Memory.Races.HbEveryRun.Unsync0
import FVM.Tests.Memory.Races.HbEveryRun.Unsync1

/-!
# The races of every interleaving of a drop and a named count

The clock pass (`FVM.Memory.Races.hbAccs`) over every interleaving of the program of
`FVM.Tests.Concurrency.Pool.Barrier.DropCount`: three members of a barrier expecting three, `T0`
writing `x` and dropping, `T1` and `T2` arriving, then reading `x`. Each part gives, for every run
that ends, the phase the drop is logged at and the number of racing pairs, without repeats, and the
number of runs:

* **A named count** (`Named0`, `NamedByOne0`, `Named1`): `T1` and `T2` name `2`, or `T1` alone
  does. Phase `0` completes on the two arrivals and counts no member gone, so a synchronising drop
  orders neither read: in every run the write races with both reads, the drop logged at phase `0`
  or `1`.
* **Through a relaxed flag** (`RelaxedFlag0`, `RelaxedFlag10`, `RelaxedFlag11`): `T2` arrives once
  `T0` has set a flag relaxed after its drop, so the drop is logged at phase `0` in every run,
  before the phase completes; the flag orders nothing, and in every run the write races with both
  reads, a race that an earlier release's rule hid.
* **No count named** (`Counted`): phase `0` counts `T0` gone and waits for its drop, which orders
  the write before both reads in every run: no race.
* **A drop that orders nothing, or none** (`Unsync0`, `Unsync1`): the write races with both reads in
  every run.

The parts build side by side (`CONTRIBUTING.md`, "Slow tests come in parts"): a program's runs are
split by the threads their first moves among several ready ones pick
(`FVM.Tests.Concurrency.Pool.Barrier.DropCount.allRunsAlong`). `Support` holds the event map and the
summary.
-/
