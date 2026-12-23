import FVM.Libraries.Memory.Binding.DRF.GraphAny
import FVM.Tests.Memory.Binding.UpdNone
import FVM.Tests.Memory.Binding.DRF.GraphJ

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.GraphAny`: DRF-SC with every source joint

* **The rule is needed** (`lostU`, `FVM.Tests.Memory.Binding.UpdNone`): the lost update
  of two SC updates that read no write is consistent under coherence-only with every source joint,
  its synchronising events are SC and it has no race of either kind, and SC rejects it
  (`lostU_not_sc`); Lemma 1 rejects it under the rule (`lostU_not_ok'`, through
  `UpdNoneOk.not_co`, as `lostU_not_ok` does by hand).
* **No convexity hypothesis** (`split`, `FVM.Tests.Memory.Binding.DRF.GraphJ`): the graph
  that shows `sc_of_cohJA` needs accesses convex in program order has an SC update that reads no
  write, coherence-after an SC write; it does not race, so Lemma 1 rejects it under the rule
  (`split_not_ok`), and `sc_of_cohAny` asks no convexity.
* **DRF-SC** (`mpU`, message passing into an SC update whose source is a plain write): with every
  source joint the update is atomic towards it; the graph is consistent, race-free with SC
  synchronisation, and no update reads no write, so the rule holds (`UpdNoneOk.of_first`) and
  `sc_of_cohAny` makes it SC-consistent (`mpU_sc`), as the checker finds.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.GraphAny

open FVM.Concurrency FVM.Concurrency.Graph
  FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Concurrency.Graph (rfOf)
open FVM.Tests.Memory.Binding.UpdNone (Ok noGrp lostU lostU_wf lostU_any lostU_not_racy)
open _root_.FVM.Memory.Binding.RaceVal (not_racyRead_of_check)
open _root_.FVM.Memory.Binding.DRF (raceFreeA_of_check scModes_of_check)
open FVM.Tests.Memory.Binding.DRF.GraphJ (GM ggrp gpos split split_wf split_coh split_sync mpU)

/-! ## The rule is needed -/

theorem lostU_sync : lostU.ScModes := scModes_of_check (by decide +kernel)

theorem lostU_free : lostU.RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **SC rejects the lost update**, though it is consistent under coherence-only with every source
joint (`lostU_any`), with SC synchronisation and no race. -/
theorem lostU_not_sc : ¬ (SC.cat : Cat Mo Nat Nat Empty).cons .anyValue lostU :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- So `sc_of_cohAny` needs the rule. -/
example : ¬ ∀ G : Gr, G.Wf →
    (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons .anyValue G →
    G.ScModes → G.RaceFreeA RC11.rs20 → (SC.cat : Cat Mo Nat Nat Empty).cons .anyValue G :=
  fun h => lostU_not_sc (h lostU lostU_wf lostU_any lostU_sync lostU_free)

/-- **Lemma 1 rejects it under the rule**: thread `1`'s update reads no write, does not race, and
has a write coherence-before it. -/
theorem lostU_not_ok' : ¬ Ok lostU := fun h =>
  h.not_co rs20_ok lostU_wf lostU_any lostU_sync ⟨_, rfl, rfl⟩ rfl lostU_not_racy ⟨0, 0⟩
    (by simp [mkG])

/-! ## No convexity hypothesis -/

/-- The update of `split` (thread `0`'s third event) does not race. -/
theorem split_not_racy : ¬ split.RacyRead ((RC11.hb RC11.rs20).den split) ⟨0, 2⟩ :=
  not_racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The rule rejects the graph that shows `sc_of_cohJA` needs convexity**: its SC update reads no
write and is coherence-after thread `1`'s SC write, which synchronises with it once read. -/
theorem split_not_ok :
    ¬ split.UpdNoneOk (RC11.hb RC11.rs20).den (racyOf (RC11.hb RC11.rs20).den) := fun h =>
  h.not_co rs20_ok split_wf split_coh split_sync.scModes ⟨_, rfl, rfl⟩ rfl split_not_racy ⟨1, 0⟩
    (by simp [mkG])

/-- It is consistent under coherence-only with every source joint, as with joint sources per
event (`split_coh`). -/
example : (Coh.catJ ggrp gpos RC11.rs20 JointRel.any : Cat GM Nat Nat Empty).cons .anyValue
    split :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## DRF-SC -/

theorem mpU_wf : mpU.Wf := wfB_iff.mp (by decide +kernel)

/-- With every source joint the update is atomic towards the plain write it reads. -/
theorem mpU_any :
    (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons .forbidden
      mpU :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem mpU_freeA : mpU.RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- No update of `mpU` reads no write, so the rule holds. -/
theorem mpU_ok : Ok mpU := UpdNoneOk.of_first fun u _ hn w hco => by
  simp only [mkG, List.mem_singleton, Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  simp [mkG, rfOf] at hn

/-- **DRF-SC with every source joint**: `mpU` is SC-consistent, every update atomic. -/
theorem mpU_sc : (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden mpU :=
  sc_of_cohAny rs20_ok mpU_wf mpU_any (scModes_of_check (by decide +kernel)) mpU_freeA mpU_ok

/-- The checker agrees. -/
example : (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden mpU :=
  cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.DRF.GraphAny
