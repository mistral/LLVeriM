import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: thread creation and joins, part 1 of 3

What a spawn, a join and the spawn-join edge make visible. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Thread creation and joins -/

/-- A write before `spawn 2` is visible to thread `2`: reading the initial `0` is forbidden,
reading `1` allowed. -/
def spawnVis (v : Nat) : Thr :=
  [[.wr .rel 0 0, .spawn 1], [.wr .rlx 0 1, .spawn 2], [.rd .rlx 0 v]]

example : ¬ Allowed .forbidden sc (spawnVis 0) [] := forbidden (by decide +kernel)
theorem spawnVis_coh : ¬ Allowed .forbidden coh (spawnVis 0) [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 (spawnVis 0) [] := forbid11OfCoh spawnVis_coh
example : ¬ Allowed .forbidden cohLoc (spawnVis 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden sc (spawnVis 1) [] := allowed (by decide +kernel)
theorem spawnVis1_rc11 : Allowed .forbidden rc11 (spawnVis 1) [] := allowed (by decide +kernel)
example : Allowed .forbidden coh (spawnVis 1) [] := cohOf11 spawnVis1_rc11

/-- A write of thread `2` is visible after `join 2`. -/
def joinVis (v : Nat) : Thr :=
  [[.wr .rel 0 0, .spawn 1], [.spawn 2, .join 2, .rd .rlx 0 v], [.wr .rlx 0 1]]

example : ¬ Allowed .forbidden sc (joinVis 0) [] := forbidden (by decide +kernel)
theorem joinVis_coh : ¬ Allowed .forbidden coh (joinVis 0) [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 (joinVis 0) [] := forbid11OfCoh joinVis_coh
example : ¬ Allowed .forbidden cohLoc (joinVis 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden rc11 (joinVis 1) [] := allowed (by decide +kernel)

/-- The spawn-join edge through a thread with no event: thread `1` writes `x := 1` and spawns
thread `2`, which does nothing; thread `3` joins thread `2` and reads `x`. The write happens before
the read through `spawn 2 → join 2`, so the initial `0` is not visible. -/
def sjVis (v : Nat) : Thr :=
  [[.wr .rel 0 0, .spawn 1, .spawn 3], [.wr .rlx 0 1, .spawn 2], [], [.join 2, .rd .rlx 0 v]]

example : ¬ Allowed .forbidden sc (sjVis 0) [] := forbidden (by decide +kernel)
theorem sjVis_coh : ¬ Allowed .forbidden coh (sjVis 0) [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 (sjVis 0) [] := forbid11OfCoh sjVis_coh
example : Allowed .forbidden rc11 (sjVis 1) [] := allowed (by decide +kernel)

end FVM.Tests.Memory.WeakModels
