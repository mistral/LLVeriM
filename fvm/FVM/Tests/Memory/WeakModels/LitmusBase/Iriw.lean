import FVM.Tests.Memory.WeakModels.Support

/-!
# The tests the mutants reuse: IRIW with SC fences

`iriwF`, with its verdicts under the coherence-only model and RC11. Sources, conventions and credits
as in `FVM.Tests.Memory.WeakModels.LitmusBase`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## IRIW -/

/-- `IRIW+fences-sc`: relaxed writes; each reader runs an SC fence between its reads. Forbidden
by the order `S` on SC fences (its fourth fence case): the fence of
thread `3` happens before its read `y = 0`, which is coherence-ordered before thread `4`'s read
`y = 1`, which happens before thread `4`'s fence; so the first fence precedes the second in `S`,
and symmetrically the second the first. RC11 forbids it by the fence part of its SC order
(`psc_F`: `[Fsc] ; hb ; eco ; hb ; [Fsc]`). -/
def iriwF : Thr :=
  [init 4, [.wr .rlx 0 1], [.wr .rlx 1 1], [.rd .rlx 0 1, .fence .sc, .rd .rlx 1 0],
    [.rd .rlx 1 1, .fence .sc, .rd .rlx 0 0]]

theorem iriwF_coh : ¬ Allowed .forbidden coh iriwF [] := forbidden (by decide +kernel)
theorem iriwF_rc11 : ¬ Allowed .forbidden rc11 iriwF [] := forbid11OfCoh iriwF_coh

end FVM.Tests.Memory.WeakModels
