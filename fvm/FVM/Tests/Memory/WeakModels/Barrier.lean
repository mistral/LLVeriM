import FVM.Tests.Concurrency.Model.Barrier
import FVM.Libraries.Memory.WeakModels.Barrier
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Barrier`

On the `Concurrency.Model` barrier tests (`FVM.Tests.Concurrency.Model.Barrier`): message passing
across a barrier (`mpBar`) and across a synchronising drop (`mpDrop`) has only the strong outcome
under RC11 and coherence-only, and without the barrier, or with an unsynchronised drop, the weak
outcome is allowed. The barrier edge is happens-before (`RC11.bar_sub_hb`), the write before the
arrival happens before the read after the leave (`RC11.hb_across_bar`), and under RC11 the read sees
the write (`RC11.sees_across_bar`).
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels.Barrier

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Barrier

-- only the strong outcome, under RC11 and coherence-only
example : ¬ Allowed .forbidden rc11 (mpBar 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden rc11 (mpBar 1) [] := allowed (by decide +kernel)
example : ¬ Allowed .forbidden coh (mpBar 0) [] := forbidden (by decide +kernel)
-- without the barrier, the weak outcome is allowed
example : Allowed .forbidden rc11 (mpNoBar 0) [] := allowed (by decide +kernel)

theorem mpBarG_rc11 : rc11.cons .forbidden mpBarG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The barrier edge is happens-before.** -/
example : (RC11.hb RC11.rs11).den mpBarG ⟨1, 1⟩ ⟨2, 1⟩ := RC11.bar_sub_hb _ _ _ mpBarG_bar

/-- **The write before the arrival happens before the read after the leave.** -/
example : (RC11.hb RC11.rs11).den mpBarG ⟨1, 0⟩ ⟨2, 2⟩ :=
  RC11.hb_across_bar _ (.inl mpBarG_w) mpBarG_bar (.inl mpBarG_r)

/-- **Under RC11 the read sees the write.** -/
example : mpBarG.Sees ⟨2, 2⟩ ⟨1, 0⟩ :=
  RC11.sees_across_bar mpBarG_wf mpBarG_rc11 (.inl mpBarG_w) mpBarG_bar (.inl mpBarG_r)
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

-- a synchronising drop: only the strong outcome, under RC11 and coherence-only
example : ¬ Allowed .forbidden rc11 (mpDrop .sync 0) [] := forbidden (by decide +kernel)
example : Allowed .forbidden rc11 (mpDrop .sync 1) [] := allowed (by decide +kernel)
example : ¬ Allowed .forbidden coh (mpDrop .sync 0) [] := forbidden (by decide +kernel)
-- an unsynchronised drop: the weak outcome is allowed
example : Allowed .forbidden rc11 (mpDrop .unsync 0) [] := allowed (by decide +kernel)
example : Allowed .forbidden coh (mpDrop .unsync 0) [] := allowed (by decide +kernel)

/-- **The write before a synchronising drop happens before the read after the leave.** -/
example : (RC11.hb RC11.rs11).den (mpDropG .sync) ⟨1, 0⟩ ⟨2, 2⟩ :=
  RC11.hb_across_bar _ (.inl mpDropG_w) mpDropG_bar (.inl mpDropG_r)

/-- **Under RC11 the read sees the write before the synchronising drop.** -/
example : (mpDropG .sync).Sees ⟨2, 2⟩ ⟨1, 0⟩ :=
  RC11.sees_across_bar (wfB_iff.mp (by decide +kernel))
    (cons_of_check (by decide +kernel) (by decide +kernel) : rc11.cons .forbidden (mpDropG .sync))
    (.inl mpDropG_w) mpDropG_bar (.inl mpDropG_r) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

end FVM.Tests.Memory.WeakModels.Barrier
