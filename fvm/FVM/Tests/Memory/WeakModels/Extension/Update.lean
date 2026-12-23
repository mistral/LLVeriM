import FVM.Tests.Concurrency.Model.Extension.Update
import FVM.Libraries.Memory.WeakModels.Extension.Update
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Extension.Update`

On the `Concurrency.Model` tests' graphs (`FVM.Tests.Concurrency.Model.Extension.Update`): an update
after a write keeps RC11 under either release sequence (`RC11.snoc_pre`), and on `G0` so do an
acquire-release update and an SC fence; an update after a write that is not coherence-maximal,
appended coherence-last, is rejected (`not_pre_snoc_upd_rc11`), and placed between the writes
it is RC11-consistent (`between`); RC11 accepts an update below a write that every order of
`po ∪ rf` puts before it (`lbUpd`).
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.Extension.Update

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.Update
open FVM.Tests.Concurrency.Model.Sink (G0_live0)

/-- RC11 with initial values `0`, over the release sequence `rs`. -/
abbrev rcI (rs : RE Mo Nat Nat Empty) : SplitModel Mo Nat Nat Empty :=
  RC11.splitInit (fun _ => 0) rs

theorem G1_pre11 : (rcI RC11.rs11).pre G1 :=
  RC11.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel))
theorem G1_pre20 : (rcI RC11.rs20).pre G1 :=
  RC11.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel))

/-- **An update reading the coherence-maximal write keeps RC11**, under the release
sequence `rs11`, for an acquire-release update. -/
example : (rcI RC11.rs11).pre (G1.snoc 1 (.upd .ar 0 1 2) (some ⟨0, 0⟩)) :=
  (RC11.snoc_pre RC11.rs11_loops G1_wf G1_pre11 G1_live (ExtOk.update G1_src)).2

/-- **and under `rs20`**, for a relaxed update. -/
example : (rcI RC11.rs20).pre (G1.snoc 1 (.upd .rlx 0 1 2) (some ⟨0, 0⟩)) :=
  (RC11.snoc_pre RC11.rs20_loops G1_wf G1_pre20 G1_live (ExtOk.update G1_src)).2

theorem G0_pre11 : (rcI RC11.rs11).pre G0 := RC11.pre_of_forbidden G0_rc11

/-- **On `G0`** (spawn, join, fences, release and acquire), an acquire-release update of `x` by
thread `0` from its source keeps RC11 and SC. -/
example : ∃ v src, (rcI RC11.rs11).pre (G0.snoc 0 (.upd .ar 0 v 9) src) ∧
    scI.pre (G0.snoc 0 (.upd .ar 0 v 9) src) :=
  let ⟨v, src, h⟩ := exists_readSrc (fun _ => 0) G0_wf 0
  ⟨v, src, (RC11.snoc_pre RC11.rs11_loops G0_wf G0_pre11 G0_live0 (ExtOk.update h)).2,
    (snoc_pre G0_wf (SC.pre_of_forbidden G0_sc) G0_live0 (ExtOk.update h)).2⟩

/-- **A fence extends `G0`** under RC11 and SC: an SC fence by thread `0`, after its SC fence and
its acquire read. -/
example : (rcI RC11.rs11).pre (G0.snoc 0 (.fence .sc) none) ∧
    scI.pre (G0.snoc 0 (.fence .sc) none) :=
  ⟨(RC11.snoc_pre RC11.rs11_loops G0_wf G0_pre11 G0_live0 (ExtOk.fence .sc 0)).2,
    (snoc_pre G0_wf (SC.pre_of_forbidden G0_sc) G0_live0 (ExtOk.fence .sc 0)).2⟩

/-- **RC11 rejects the update reading `x := 1`, appended coherence-last**, whatever the release
sequence. -/
example (rs : RE Mo Nat Nat Empty) : ¬ (rcI rs).pre (G2.snoc 1 (.upd .rlx 0 1 3) (some ⟨0, 0⟩)) :=
  not_pre_snoc_upd_rc11 G2_wf rfl (List.mem_singleton.mpr rfl)

/-- **The update placed between the writes is RC11-consistent**, under
either release sequence. -/
theorem between_rc11 : rc11.cons .forbidden between :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem between_rc20 : rc20.cons .forbidden between :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **RC11 accepts it**, under the release sequence `rs11`: the accesses are relaxed. -/
theorem lbUpd_rc11 : (rcI RC11.rs11).pre lbUpd :=
  ⟨cons_of_check (src := .anyValue) (by decide +kernel) (by decide +kernel), lbUpd_initVal⟩

end FVM.Tests.Memory.WeakModels.Extension.Update
