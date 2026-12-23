import FVM.Libraries.Concurrency.Model.Extension.Fit
import FVM.Libraries.Concurrency.Model.Extension.JointUpd
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Extension.JointUpd`

At the tests' modes (`Mo`, no apart modes: a source is joint when it is atomic):

* **An update whose source is plain** (`GA`): thread `0` writes `x := 1` plainly, then `x := 2`
  relaxed, then reads `3`; thread `1` updates `x` from `1` to `3`, reading the plain write and
  coherence-after `x := 2`, and thread `0`'s read reads the update. SC rejects it; so does
  SC's order alone (`scOrd`, SC without its `atomicity` axiom): the update from-reads `x := 2`,
  which is coherence-before it. SC with update atomicity among joint sources accepts it.
* **An update whose source is joint keeps atomicity** (`GB`): it reads a relaxed `x := 2` and is
  coherence-after a relaxed `x := 5` after it; both rejected.
* **An update with no source** (`GC`, the initial value) is read in two parts too: coherence-after
  `x := 2` that does not happen before it, read by thread `0`; SC rejects, SC with update atomicity
  among joint sources accepts.
* **The read part follows program order** (`GD`): the update of `GA` in thread `0`, after
  `x := 2`, reading the plain `x := 1`, is rejected by SC with update atomicity among joint
  sources.
* **Events of one access** (`GE`, modes with a group and a position): thread `1`'s two updates are
  one access over `x` and `y`, each reading a plain write and coherence-after a relaxed write of
  thread `0`, whose reads read those relaxed writes. With every event its own access, program
  order from the update of `x` to the update of `y` enters the latter's read part, and SC with
  update atomicity among joint sources finds a cycle; with the access's group and positions
  (`RE.sameAccB`) it accepts.
* **A torn update, per event and per access** (`tornU`, modes with a group and a position): thread
  `0` writes `x` and `y` as one relaxed access, then `x := 2` relaxed; thread `1` updates `x` and
  `y` as one relaxed access, its event at `x` reading thread `0`'s access, coherence-after `x := 2`,
  its event at `y` reading the initial value. Per event the event at `x` has a joint source and
  keeps atomicity, so SC with update atomicity among joint sources rejects it; per access
  (`JointRel.acc`) the access reads two writes, both events are read in two parts, and it accepts
  it.
* **The per-access reading is not extensible by a sink** (`tornU0`, `tornU1`): with only the
  update's event at `x` (`tornU0`) the access is not complete and the per-access model accepts;
  appending its event at `y`, reading thread `0`'s access, coherence-last there, makes the event at
  `x` joint, and it rejects (`tornU1`). Per event both are rejected.
* **Every source joint** (`JointRel.any`): the update of `GA` keeps atomicity towards its plain
  source, and SC through it rejects `GA`; the update of `GC`, which reads no write, is still read
  in two parts, and SC through it accepts `GC`.
* **Fitness** (`FVM.Libraries.Concurrency.Model.Extension.Fit`): SC with initial values is fit in
  order (`SC.fit`), and so is its variant with update atomicity among joint sources, event by event
  and with every source joint (`SC.fitJ`, the second with `JointRel.any_bounded`).
* **Joint sources read apartness from the write** (`GBO`, `GB` at the one-sided modes `OM`): an
  update at the high level reading a relaxed write at the low level, coherence-before another
  write, has no joint source, the low mode being apart from the high one, and SC with update
  atomicity among joint sources accepts it; with the levels swapped the source is joint and it
  rejects it. At every mode type, a source is joint per event exactly when it is an atomic source
  of synchronising reads-from.
-/

namespace FVM.Tests.Concurrency.Model.Extension.JointUpd

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- No groups: every event is an access of its own. -/
def noGrp : Mo → Option Nat := fun _ => none

/-- SC with update atomicity among joint sources, at the model tests' labels. -/
abbrev scJ : Cat Mo Nat Nat Empty := SC.catJ noGrp fun _ => 0

/-- SC's order alone: SC without its `atomicity` axiom. -/
abbrev scOrd : Cat Mo Nat Nat Empty where
  axs := [.acyclic (RE.union RE.po RE.com)]
  hb := RE.plus (RE.union RE.po RE.rf)

/-! `not_cons_of_check`, a graph from lists inconsistent when its checks fail, is `Model.Check`'s,
opened here. -/
open FVM.Concurrency.Check (not_cons_of_check)

/-! ## An update whose source is plain -/

/-- `x := 1` plain, `x := 2` relaxed, a read of `3` (thread `0`); an update of `x` from `1` to
`3` (thread `1`), coherence-last, reading `x := 1`; the read reads the update. -/
abbrev GA : Model.Gr := mkG [[.wr .na 0 1, .wr .rlx 0 2, .rd .rlx 0 3], [.upd .rlx 0 1 3]]
  [(⟨0, 2⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩)]

theorem GA_wf : GA.Wf := wfB_iff.mp (by decide +kernel)

/-- The update from-reads `x := 2`, which is coherence-before it. -/
example : GA.fr ⟨1, 0⟩ ⟨0, 1⟩ ∧ GA.co ⟨0, 1⟩ ⟨1, 0⟩ :=
  ⟨⟨by decide, ⟨0, 0⟩, rfl, (coOf_iff _ _).mp (by decide)⟩, (coOf_iff _ _).mp (by decide)⟩

/-- **SC rejects it, and so does SC's order alone.** -/
example : ¬ sc.cons .forbidden GA := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)
example : ¬ scOrd.cons .forbidden GA := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-- **SC with update atomicity among joint sources accepts it.** -/
example : scJ.cons .forbidden GA := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## An update whose source is joint -/

/-- `x := 2`, then `x := 5`, relaxed (thread `0`); an update reading `x := 2`, coherence-last
(thread `1`). -/
abbrev GB : Model.Gr := mkG [[.wr .rlx 0 2, .wr .rlx 0 5], [.upd .rlx 0 2 3]]
  [(⟨1, 0⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩)]

/-- **Atomicity stays among joint sources.** -/
example : ¬ scJ.cons .forbidden GB := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-! ## An update with no source -/

/-- `x := 2` relaxed and a read of `3` (thread `0`); an update reading the initial value `0`,
coherence-after `x := 2` (thread `1`); the read reads the update. -/
abbrev GC : Model.Gr := mkG [[.wr .rlx 0 2, .rd .rlx 0 3], [.upd .rlx 0 0 3]]
  [(⟨0, 1⟩, ⟨1, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- **SC rejects it, SC with update atomicity among joint sources accepts it**, sourceless reads
allowed. -/
example : ¬ sc.cons .anyValue GC := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)
example : scJ.cons .anyValue GC := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## The read part follows program order -/

/-- `GA`'s update in thread `0`, after `x := 2`. -/
abbrev GD : Model.Gr := mkG [[.wr .na 0 1, .wr .rlx 0 2, .upd .rlx 0 1 3]]
  [(⟨0, 2⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨0, 2⟩), (⟨0, 0⟩, ⟨0, 2⟩)]

/-- **An update cannot read past a write before it in program order.** -/
example : ¬ scJ.cons .forbidden GD := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-! ## Events of one access -/

/-- The tests' modes with a group and a position in the access. -/
abbrev PM := Mo × Nat × Nat

instance : ModeClass PM where
  atomic m := ModeClass.atomic m.1
  rel m := ModeClass.rel m.1
  acq m := ModeClass.acq m.1
  sc m := ModeClass.sc m.1

/-- the group of an access -/
def pgrp (m : PM) : Option Nat := some m.2.1
/-- the position in its access -/
def ppos (m : PM) : Nat := m.2.2

/-- Thread `0`: plain `x := 1` and `y := 2` (two accesses), then one relaxed access writing `3` to
`x` and `y`, then one relaxed access reading them; thread `1`: one relaxed access updating `x` and
`y` from `1` and `2` to `4`, coherence-last at both. -/
abbrev GE : Graph PM Nat Nat Empty := mkG
  [[.wr (.na, 0, 0) 0 1, .wr (.na, 1, 0) 1 2, .wr (.rlx, 2, 0) 0 3, .wr (.rlx, 2, 1) 1 3,
    .rd (.rlx, 3, 0) 0 3, .rd (.rlx, 3, 1) 1 3],
   [.upd (.rlx, 4, 0) 0 1 4, .upd (.rlx, 4, 1) 1 2 4]]
  [(⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨0, 4⟩, ⟨0, 2⟩), (⟨0, 5⟩, ⟨0, 3⟩)]
  [(⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩),
   (⟨0, 1⟩, ⟨0, 3⟩), (⟨0, 3⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **With the access's group and positions, SC with update atomicity among joint sources accepts
it**; with every event its own access it does not. -/
example : (SC.catJ pgrp ppos : Cat PM Nat Nat Empty).cons .forbidden GE :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example :
    ¬ (SC.catJ (fun _ => (none : Option Nat)) ppos : Cat PM Nat Nat Empty).cons .forbidden GE :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## A torn update, per event and per access -/

/-- The last event of an access: every grouped access these tests read per access has two
events. -/
def plst (m : PM) : Bool := m.2.2 == 1

/-- SC with update atomicity among per-access joint sources. -/
abbrev scA : Cat PM Nat Nat Empty := SC.catJ pgrp ppos (JointRel.acc pgrp ppos plst)

/-- Thread `0`: one relaxed access writing `1` to `x` and `y`, then `x := 2` relaxed; thread `1`:
one relaxed access updating `x` from `1` (read from thread `0`'s access) and `y` from the initial
value, coherence-after `x := 2` and after thread `0`'s `y`. -/
abbrev tornU : Graph PM Nat Nat Empty := mkG
  [[.wr (.rlx, 2, 0) 0 1, .wr (.rlx, 2, 1) 1 1, .wr (.rlx, 3, 0) 0 2],
   [.upd (.rlx, 5, 0) 0 1 3, .upd (.rlx, 5, 1) 1 0 4]]
  [(⟨1, 0⟩, ⟨0, 0⟩)]
  [(⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **Per event the event at `x` keeps atomicity, and SC with update atomicity among joint
sources rejects it.** -/
example : ¬ (SC.catJ pgrp ppos : Cat PM Nat Nat Empty).cons .anyValue tornU :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per access both events are read in two parts, and SC with update atomicity among
per-access joint sources accepts it.** -/
example : scA.cons .anyValue tornU := cons_of_check (by decide +kernel) (by decide +kernel)

/-- `tornU` with only thread `1`'s event at `x`. -/
abbrev tornU0 : Graph PM Nat Nat Empty := mkG
  [[.wr (.rlx, 2, 0) 0 1, .wr (.rlx, 2, 1) 1 1, .wr (.rlx, 3, 0) 0 2],
   [.upd (.rlx, 5, 0) 0 1 3]]
  [(⟨1, 0⟩, ⟨0, 0⟩)]
  [(⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩)]

/-- `tornU0` extended by the event at `y`, reading thread `0`'s access there, coherence-last. -/
abbrev tornU1 : Graph PM Nat Nat Empty := mkG
  [[.wr (.rlx, 2, 0) 0 1, .wr (.rlx, 2, 1) 1 1, .wr (.rlx, 3, 0) 0 2],
   [.upd (.rlx, 5, 0) 0 1 3, .upd (.rlx, 5, 1) 1 1 4]]
  [(⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 1⟩)]
  [(⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **Per access the incomplete access is read in two parts**, and the models accept it ... -/
example : scA.cons .forbidden tornU0 := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **... and its completion makes the event at `x` joint, which they reject.** -/
example : ¬ scA.cons .forbidden tornU1 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per event both are rejected.** -/
example : ¬ (SC.catJ pgrp ppos : Cat PM Nat Nat Empty).cons .forbidden tornU0 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ (SC.catJ pgrp ppos : Cat PM Nat Nat Empty).cons .forbidden tornU1 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Every source joint -/

/-- SC with every source joint (`JointRel.any`). -/
abbrev scAny : Cat Mo Nat Nat Empty := SC.catJ noGrp (fun _ => 0) .any

/-- **Every source joint: an update keeps atomicity towards a plain source** (`GA`), which the
per-event reading reads in two parts. -/
example : ¬ scAny.cons .forbidden GA := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-- **An update with no source is still read in two parts** (`GC`). -/
example : scAny.cons .anyValue GC := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **SC is fit in order, and so is its variant, event by event and with every source joint.** -/
example : (SC.splitInit (fun _ => 0) : SplitModel Mo Nat Nat Empty).Fit (fun _ => 0) := SC.fit
example : (SC.splitInitJ noGrp (fun _ => 0) (fun _ => 0) : SplitModel Mo Nat Nat Empty).Fit
    (fun _ => 0) := SC.fitJ
example : (SC.splitInitJ noGrp (fun _ => 0) (fun _ => 0) .any : SplitModel Mo Nat Nat Empty).Fit
    (fun _ => 0) := SC.fitJ JointRel.any_bounded

/-! ## Joint sources read apartness from the write -/

#guard !Lab.jointSrc (Lab.wr (OM.low .rlx) 0 2 : OL) (.upd (OM.high .rlx) 0 2 3)
#guard Lab.jointSrc (Lab.wr (OM.high .rlx) 0 2 : OL) (.upd (OM.low .rlx) 0 2 3)

/-- SC with update atomicity among joint sources, at the one-sided modes. -/
abbrev scJO : Cat OM Nat Nat Empty := SC.catJ (fun _ => (none : Option Nat)) fun _ => 0

/-- `GB` at the one-sided modes: `x := 2` relaxed at level `w`, then `x := 5` (thread `0`); an
update at level `u` reading `x := 2`, coherence-last (thread `1`). -/
abbrev GBO (w u : OM) : Graph OM Nat Nat Empty :=
  mkG [[.wr w 0 2, .wr (OM.low .rlx) 0 5], [.upd u 0 2 3]]
    [(⟨1, 0⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 0⟩)]

/-- **A low source of a high update is not joint**: the update is read in two parts. -/
example : scJO.cons .forbidden (GBO (OM.low .rlx) (OM.high .rlx)) :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **A high source of a low update is joint**: atomicity forbids `x := 5` between them. -/
example : ¬ scJO.cons .forbidden (GBO (OM.high .rlx) (OM.low .rlx)) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per event, a source is joint exactly when it is an atomic source of synchronising
reads-from**, at every mode type. -/
example {Md X V O : Type} [ModeClass Md] (G : Graph Md X V O) (w r : Eid) :
    (RE.rfJ : RE Md X V O).den G w r ↔
      (RE.rfS : RE Md X V O).den G w r ∧ G.has (Lab.md ModeClass.atomic) w := by
  rw [RE.den_rfS]
  constructor
  · rintro ⟨hrf, lw, lr, hw, hr, hj⟩
    simp only [Lab.jointSrc, Bool.and_eq_true, Bool.not_eq_true'] at hj
    exact ⟨⟨hrf, lw, lr, hw, hr, hj.1⟩, lw, hw, hj.2⟩
  · rintro ⟨⟨hrf, lw, lr, hw, hr, hap⟩, lw', hw', hat⟩
    rw [hw] at hw'
    cases hw'
    exact ⟨hrf, lw, lr, hw, hr, by simp [Lab.jointSrc, hap, hat]⟩

end FVM.Tests.Concurrency.Model.Extension.JointUpd
