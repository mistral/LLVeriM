import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: thread creation and joins, part 2 of 3

SC accesses across a spawn (`sbSpawn`, `sbSpawnF`). Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## SC accesses and no-thin-air across thread creation and joins -/

/-- `SB+sc` across a spawn: thread `1` writes `x :=sc 1` and spawns thread `2`, whose first event
reads `y =sc 0`; thread `3` writes `y :=sc 1` and reads `x =sc 0`. The write of `x` is sequenced
before the creation of thread `2`, which synchronises with its start, so it strongly happens before
thread `2`'s read and precedes it in the order `S`; with the two from-reads and thread `3`'s order
that is a cycle in `S`: forbidden. RC11's SC order uses program order for this
(`FVM.Memory.WeakModels.RC11`). -/
def sbSpawn : Thr :=
  [[.wr .rel 0 0, .wr .rel 1 0, .spawn 1, .spawn 3], [.wr .sc 0 1, .spawn 2], [.rd .sc 1 0],
   [.wr .sc 1 1, .rd .sc 0 0]]

example : ¬ Allowed .forbidden sc sbSpawn [] := forbidden (by decide +kernel)
theorem sbSpawn_coh : ¬ Allowed .forbidden coh sbSpawn [] := forbidden (by decide +kernel)
theorem sbSpawn_rc11 : ¬ Allowed .forbidden rc11 sbSpawn [] := forbid11OfCoh sbSpawn_coh
example : ¬ Allowed .forbidden rc20 sbSpawn [] := forbidden (by decide +kernel)

/-- `sbSpawn` with a no-op acquire fence as thread `2`'s first event: forbidden as well. With the
order within a thread in the SC order, `sbSpawn` would be allowed and this one forbidden (through
`sb|≠loc ; hb ; sb|≠loc`, from the write to the fence to the read): a no-op fence would change the
verdict. -/
def sbSpawnF : Thr :=
  [[.wr .rel 0 0, .wr .rel 1 0, .spawn 1, .spawn 3], [.wr .sc 0 1, .spawn 2],
   [.fence .acq, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 0]]

theorem sbSpawnF_coh : ¬ Allowed .forbidden coh sbSpawnF [] := forbidden (by decide +kernel)
example : ¬ Allowed .forbidden rc11 sbSpawnF [] := forbid11OfCoh sbSpawnF_coh

end FVM.Tests.Memory.WeakModels
