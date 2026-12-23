import FVM.Tests.Memory.WeakModels.Support

/-!
# The tests the mutants reuse: the SC order

`scbPol`, with its verdicts under the coherence-only model and RC11. Sources, conventions and
credits as in `FVM.Tests.Memory.WeakModels.LitmusBase`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## The SC order -/

/-- `SB+sc` closed by message passing: `x :=sc 1; y :=rel 1 ‖ y =acq 1; z =sc 0 ‖ z :=sc 1;
x =sc 0` (`z` is location `2`). The write `x :=sc 1` strongly happens before the read `z =sc 0`
(sequenced before the release, which synchronises with the acquire, which is sequenced before the
read: the third case of strongly happens before), so it precedes it in the order `S`; with the
two from-reads and thread `3`'s order that is a cycle in `S`:
forbidden. In RC11 only the `sb|≠loc ; hb ; sb|≠loc` part of `scb` orders the two accesses: they
are in sibling threads, at different locations, and no SC fence is involved. -/
def scbPol : Thr :=
  [[.wr .rel 0 0, .wr .rel 1 0, .wr .rel 2 0, .spawn 1, .spawn 2, .spawn 3],
   [.wr .sc 0 1, .wr .rel 1 1], [.rd .acq 1 1, .rd .sc 2 0], [.wr .sc 2 1, .rd .sc 0 0]]

theorem scbPol_coh : ¬ Allowed .forbidden coh scbPol [] := forbidden (by decide +kernel)
theorem scbPol_rc11 : ¬ Allowed .forbidden rc11 scbPol [] := forbid11OfCoh scbPol_coh

end FVM.Tests.Memory.WeakModels
