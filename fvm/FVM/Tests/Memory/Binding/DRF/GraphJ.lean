import FVM.Libraries.Memory.Binding.DRF.GraphJ
import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Tests of `DRF.GraphJ`: DRF-SC through updates read in two parts, and why convexity

* **Message passing into an update read in two parts** (`mpU`): thread `0` writes `x := 1`
  plainly, then the flag `y := 1` (SC); thread `1` reads the flag (SC), then updates `x` (SC) from
  the plain write, a source that is not joint, so the update is read in two parts. Every event is
  an access of its own. It is race-free and consistent under coherence-only through updates read
  in two parts, so `sc_of_cohJ` makes it consistent under SC through them, as the checker finds.
* **An access that is not convex** (`split`, modes with a group and a position): thread `0` writes
  `y := 1` (SC), writes a private `w` plainly, then updates `z` (SC) reading its initial value,
  coherence-after thread `1`'s write of `z`; the write of `y` and the update are one access
  (group `0`, positions `0` and `2`), the plain write is of another. Thread `1` writes `z := 1`,
  then reads the initial value of `y` (both SC). It is race-free, in the fragment, and consistent
  under coherence-only through updates read in two parts; SC through them rejects it. Its access
  is not convex (`split_not_convex`): the plain write is between two of its events. With the
  plain write before the access (`splitC`), both models accept it.
* **A convex access of several events** (`splitC`): its graph has no spawn, join or barrier label,
  so program order is same-thread order (`po_idx_of_loc`) and convexity is decided on the events
  (`accConvex_of_check`, in `FVM.Libraries.Memory.Binding.DRF.Check`); its access, the write of
  `y` and the update, is convex (`splitC_convex`). Race-free, its synchronising events SC and
  consistent under coherence-only through updates read in two parts, it is consistent under SC
  through them by `sc_of_cohJ` (`splitC_sc`), not by the checker.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF.GraphJ

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
  FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

open _root_.FVM.Memory.Binding.DRF (po_idx_of_loc locsB loc_of_locsB convexB accConvex_of_check)

/-! ## Message passing into an update read in two parts -/

/-- No groups: every event is an access of its own. -/
abbrev noGrp : Mo → Option Nat := fun _ => none

/-- Thread `0`: `x := 1` plain, `y := 1` SC; thread `1`: a read of `y = 1`, then an update of `x`
from `1` to `2`, both SC. -/
abbrev mpU : FVM.Tests.Concurrency.Model.Gr := mkG [[.wr .na 0 1, .wr .sc 1 1], [.rd .sc 1 1, .upd .sc 0 1 2]]
  [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨1, 1⟩)]

theorem mpU_wf : mpU.Wf := wfB_iff.mp (by decide +kernel)

theorem mpU_coh :
    (Coh.catJ noGrp (fun _ => 0) RC11.rs20 : Cat Mo Nat Nat Empty).cons .forbidden mpU :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem mpU_free : mpU.RaceFree RC11.rs20 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **DRF-SC through updates read in two parts**: accesses of one event each are convex, program
order being irreflexive in a consistent graph. -/
theorem mpU_sc : (SC.catJ noGrp (fun _ => 0) : Cat Mo Nat Nat Empty).cons .forbidden mpU :=
  sc_of_cohJ rs20_ok mpU_wf mpU_coh (scSync_of_check (by decide +kernel)) mpU_free
    (accConvex_none (fun a h => hb_irrefl_cohJ rs20_ok.back mpU_wf mpU_coh a
      (RC11.po_sub_hb _ _ _ h)) _)

/-- The checker agrees. -/
example : (SC.catJ noGrp (fun _ => 0) : Cat Mo Nat Nat Empty).cons .forbidden mpU :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The update is read in two parts: its source is plain, so SC with every update atomic, whose
order is the same here, accepts it too, and RC11 through such updates as well. -/
example : (RC11.catJ noGrp (fun _ => 0) RC11.rs20 : Cat Mo Nat Nat Empty).cons .forbidden mpU :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## An access that is not convex -/

/-- C11's modes with a group and a position in the access. -/
abbrev GM := Mo × Nat × Nat

instance : ModeClass GM where
  atomic m := ModeClass.atomic m.1
  rel m := ModeClass.rel m.1
  acq m := ModeClass.acq m.1
  sc m := ModeClass.sc m.1

instance : ScLaws GM where
  sc_atomic m h := ScLaws.sc_atomic m.1 h
  sc_rel m h := ScLaws.sc_rel m.1 h
  sc_acq m h := ScLaws.sc_acq m.1 h

/-- the group of an access -/
abbrev ggrp (m : GM) : Option Nat := some m.2.1
/-- the position in its access -/
abbrev gpos (m : GM) : Nat := m.2.2

/-- Thread `0`: `y := 1` (SC, group `0`, position `0`), `w := 1` plain (group `1`), an update of
`z` from its initial `0` to `2` (SC, group `0`, position `2`); thread `1`: `z := 1`, a read of the
initial `y = 0` (SC). Locations: `y` is `0`, `z` is `1`, `w` is `2`. -/
abbrev split : Graph GM Nat Nat Empty := mkG
  [[.wr (.sc, 0, 0) 0 1, .wr (.na, 1, 0) 2 1, .upd (.sc, 0, 2) 1 0 2],
   [.wr (.sc, 2, 0) 1 1, .rd (.sc, 3, 0) 0 0]]
  [] [(⟨1, 0⟩, ⟨0, 2⟩)]

theorem split_wf : split.Wf := wfB_iff.mp (by decide +kernel)

/-- **Consistent under coherence-only through updates read in two parts**: its partial SC order
reaches the update only by program order from the write of `y`, of its access, which does not
enter its read part. -/
theorem split_coh :
    (Coh.catJ ggrp gpos RC11.rs20 : Cat GM Nat Nat Empty).cons .anyValue split :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem split_sync : split.ScSync := scSync_of_check (by decide +kernel)

theorem split_free : split.RaceFree RC11.rs20 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **SC through updates read in two parts rejects it**: program order from the plain write enters
the update's read part, whose from-read of `z := 1` closes store buffering's cycle. -/
theorem split_not_sc : ¬ (SC.catJ ggrp gpos : Cat GM Nat Nat Empty).cons .anyValue split :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- **Its access is not convex**: the plain write is between the write of `y` and the update. -/
theorem split_not_convex : ¬ split.AccConvex ggrp gpos := fun h => by
  have := h ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 2⟩ _ _ _ rfl rfl rfl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
    (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))) (by decide)
  revert this; decide

/-- So the convexity hypothesis of `sc_of_cohJ` is needed. -/
example : ¬ ∀ G : Graph GM Nat Nat Empty, G.Wf →
    (Coh.catJ ggrp gpos RC11.rs20 : Cat GM Nat Nat Empty).cons .anyValue G → G.ScSync →
    G.RaceFree RC11.rs20 → (SC.catJ ggrp gpos : Cat GM Nat Nat Empty).cons .anyValue G :=
  fun h => split_not_sc (h split split_wf split_coh split_sync split_free)

/-- `split` with the plain write before the access, the update at position `1`. -/
abbrev splitC : Graph GM Nat Nat Empty := mkG
  [[.wr (.na, 1, 0) 2 1, .wr (.sc, 0, 0) 0 1, .upd (.sc, 0, 1) 1 0 2],
   [.wr (.sc, 2, 0) 1 1, .rd (.sc, 3, 0) 0 0]]
  [] [(⟨1, 0⟩, ⟨0, 2⟩)]

/-- **With the plain write before the access, both models accept it.** -/
example : (Coh.catJ ggrp gpos RC11.rs20 : Cat GM Nat Nat Empty).cons .anyValue splitC :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : (SC.catJ ggrp gpos : Cat GM Nat Nat Empty).cons .anyValue splitC :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## A convex access of several events -/

theorem splitC_wf : splitC.Wf := wfB_iff.mp (by decide +kernel)

theorem splitC_coh :
    (Coh.catJ ggrp gpos RC11.rs20 : Cat GM Nat Nat Empty).cons .anyValue splitC :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem splitC_sync : splitC.ScSync := scSync_of_check (by decide +kernel)

theorem splitC_free : splitC.RaceFree RC11.rs20 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **`splitC`'s access is convex**: the write of `y` and the update are consecutive in thread
`0`, and program order is same-thread order, the graph having no spawn, join or barrier label. -/
theorem splitC_convex : splitC.AccConvex ggrp gpos :=
  accConvex_of_check (by decide +kernel) (by decide +kernel)

/-- **DRF-SC through updates read in two parts gives `splitC`'s acceptance**, an access of two
events: race-free, its synchronising events SC, consistent under coherence-only through such
updates, and convex (`sc_of_cohJ`). -/
theorem splitC_sc : (SC.catJ ggrp gpos : Cat GM Nat Nat Empty).cons .anyValue splitC :=
  sc_of_cohJ rs20_ok splitC_wf splitC_coh splitC_sync splitC_free splitC_convex

end FVM.Tests.Memory.Binding.DRF.GraphJ
