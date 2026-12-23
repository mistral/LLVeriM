import FVM.Libraries.Memory.WeakModels.Extension.RC11
import FVM.Tests.Concurrency.Model.Sink
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Extension.RC11`

`Extend` and `OneThread` on the model tests' graph `G0` (spawn, join, fences, a release write and
acquire reads): a read and a release write extend `G0` under RC11 with initial values, over either
release sequence (`RC11.snoc_pre`), and SC's extensibility is rederived by the structural lemma
(`SC.snoc_pre_of_sink`); on one thread no RC11-consistent graph has a read return an older write
(`RC11.seesLatest_of_graph`), by RC11's coherence (`RC11.noPoCom`).
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.Extension.RC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Tests.Concurrency.Model.Sink (G0_live0)

/-- RC11 with initial values `0`, at the model tests' labels. -/
abbrev rcI (rs : RE Mo Nat Nat Empty) : SplitModel Mo Nat Nat Empty :=
  RC11.splitInit (fun _ => 0) rs

theorem G0_pre11 : (rcI RC11.rs11).pre G0 := RC11.pre_of_forbidden G0_rc11
theorem G0_pre20 : (rcI RC11.rs20).pre G0 := RC11.pre_of_forbidden G0_rc20

/-- **A read of `x` by thread `0` from its source extends `G0` consistently** (`G0` has spawn,
join, fences, a release write and acquire reads), under the release sequence `rs11`. -/
example : ∃ v src, (G0.snoc 0 (.rd .acq 0 v) src).Wf ∧
    (rcI RC11.rs11).pre (G0.snoc 0 (.rd .acq 0 v) src) :=
  let ⟨v, src, h⟩ := exists_readSrc (fun _ => 0) G0_wf 0
  ⟨v, src, RC11.snoc_pre RC11.rs11_loops G0_wf G0_pre11 G0_live0 (ExtOk.read (m := .acq) h)⟩

/-- **So does a release write of `y`**, under the release sequence `rs20`. -/
example : (G0.snoc 0 (.wr .rel 1 5) none).Wf ∧
    (rcI RC11.rs20).pre (G0.snoc 0 (.wr .rel 1 5) none) :=
  RC11.snoc_pre RC11.rs20_loops G0_wf G0_pre20 G0_live0
    (ExtOk.write (init := fun _ => 0) Mo.rel 1 5)

/-- SC's extensibility, rederived by the structural lemma. -/
example : (SC.splitInit (fun _ => 0) : SplitModel Mo Nat Nat Empty).pre
    (G0.snoc 0 (.wr .rlx 1 5) none) :=
  SC.snoc_pre_of_sink G0_wf (SC.pre_of_forbidden G0_sc) G0_live0
    (ExtOk.write (init := fun _ => 0) Mo.rlx 1 5)

/-- `x := 1` relaxed, `x := 2` release, then an acquire read of `x` returning `v`. -/
def ls (v : Nat) : List L := [.wr .rlx 0 1, .wr .rel 0 2, .rd .acq 0 v]

/-- **On one thread, no RC11-consistent graph has the read return the older write**, under either
release sequence (`RC11.seesLatest_of_graph`: coherence alone). -/
example (rs : RE Mo Nat Nat Empty) (G : Graph Mo Nat Nat Empty)
    (hlab : ∀ e, G.lab e = if e.tid = 0 then (ls 1)[e.idx]? else none) (hw : G.Wf) :
    ¬ (rcI rs).pre G := fun hc =>
  absurd (RC11.seesLatest_of_graph hlab hw hc 2 (by decide) .acq 0 1 rfl) (by decide)

/-- **RC11's coherence forbids a read before a write in program order from reading it**
(`RC11.noPoCom`). -/
example (G : Graph Mo Nat Nat Empty) (hc : rc11.cons .forbidden G) : G.NoPoCom :=
  RC11.noPoCom (RC11.irrefl_hb_eco hc)

end FVM.Tests.Memory.WeakModels.Extension.RC11
