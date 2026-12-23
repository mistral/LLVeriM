import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: thread creation and joins, part 3 of 3

SC accesses across a join (`sbJoin`) and load buffering across a spawn (`lbSpawn`). Sources,
conventions and credits as in `FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-- `SB+sc` across a join: thread `2` writes `x :=sc 1`; thread `1` joins it and reads `y =sc 0`;
thread `3` writes `y :=sc 1` and reads `x =sc 0`. The completion of thread `2` synchronises with
the return of the join: forbidden, as `sbSpawn`. -/
def sbJoin : Thr :=
  [[.wr .rel 0 0, .wr .rel 1 0, .spawn 1, .spawn 3], [.spawn 2, .join 2, .rd .sc 1 0],
   [.wr .sc 0 1], [.wr .sc 1 1, .rd .sc 0 0]]

example : ¬ Allowed .forbidden sc sbJoin [] := forbidden (by decide +kernel)
theorem sbJoin_coh : ¬ Allowed .forbidden coh sbJoin [] := forbidden (by decide +kernel)
theorem sbJoin_rc11 : ¬ Allowed .forbidden rc11 sbJoin [] := forbid11OfCoh sbJoin_coh

/-- Load buffering across a spawn: thread `1` reads `x = 1` and spawns thread `2`, which writes
`y := 1`; thread `3` reads `y = 1` and writes `x := 1`, all relaxed. The `po ∪ rf` cycle goes
through the spawn edge; `sb ∪ rf` has none. RC11's no-thin-air over program order forbids it, a
strengthening of RC11 (whose axiom is over `sb`) that no implementation shows and that the
construction theorem needs (`FVM.Memory.WeakModels.RC11`; docs: graphs and models, "Closed prefixes and
the construction"); the coherence-only model allows it. -/
def lbSpawn : Thr :=
  [[.wr .rel 0 0, .wr .rel 1 0, .spawn 1, .spawn 3], [.rd .rlx 0 1, .spawn 2], [.wr .rlx 1 1],
   [.rd .rlx 1 1, .wr .rlx 0 1]]

example : ¬ Allowed .forbidden sc lbSpawn [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 lbSpawn [] := forbidden (by decide +kernel)
example : Allowed .forbidden coh lbSpawn [] := allowed (by decide +kernel)

end FVM.Tests.Memory.WeakModels
