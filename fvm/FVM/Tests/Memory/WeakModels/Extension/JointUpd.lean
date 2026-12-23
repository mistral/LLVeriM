import FVM.Tests.Concurrency.Model.Extension.JointUpd
import FVM.Libraries.Memory.WeakModels.Extension.Fit
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Extension.JointUpd` and `FVM.Libraries.Memory.WeakModels.Extension.Fit`

On the `Concurrency.Model` tests' graphs (`FVM.Tests.Concurrency.Model.Extension.JointUpd`): RC11
rejects the update whose source is plain (`GA`) and RC11 with update atomicity among joint sources
(`rcJ`) accepts it, keeps atomicity among joint sources (`GB`), accepts the update with no source
(`GC`), rejects the read part against program order (`GD`), accepts the events of one access
with their group and positions (`GE`), and, per event and per access (`rcA`), behaves on the
torn update as SC does (`tornU`, `tornU0`, `tornU1`).

* **Coherence only through updates read in two parts** (`cohJ`): it accepts `GA` and `GC`, keeps
  atomicity among joint sources (`GB`), accepts relaxed load buffering, which RC11 through such
  updates rejects (`GLB`), and rejects a plain update reading its own write (`GSelf`), which
  RC11's coherence axioms through such updates alone accept. Per access it accepts the torn
  update.
* **A forced racing source** (`GRmw`, `GRmwS`): two acquire-release updates, each racing with
  the plain write coherence-before it, have only cyclic revaluations under coherence-only
  without joint sources (`GRmw`), and through updates read in two parts, per event and per
  access, once a release write of each update's thread precedes it in program order and
  coherence (`GRmwS`): RC11 rejects the log coherence-only accepts.
* **Fitness for a language bound to the model** (`FVM.Libraries.Memory.WeakModels.Extension.Fit`):
  coherence-only, through such updates or not, is fit on whole runs (`Coh.fitW`, `Coh.fitWJ`),
  RC11, through them or not, in order (`RC11.fit`, `RC11.fitJ`).
* **Every source joint** (`JointRel.any`): the update of `GA` keeps atomicity towards its plain
  source, and RC11 and coherence-only through it reject `GA`; the update of `GC`, which reads no
  write, is still read in two parts, and RC11 through it accepts `GC`. The reading is bounded
  (`JointRel.any_bounded`), so coherence-only through it is fit on whole runs and RC11 through it
  in order.
* **Where every update has a joint source** (`JointRel.AllJoint`): `GB`'s update reads a relaxed
  write, so RC11 and coherence-only reject `GB` as their forms through updates read in two parts
  do (`RC11.cons_iff_catJ_of_joint`, `Coh.cons_iff_catJ_of_joint`), the forms' verdicts giving the
  models' and the models' giving the forms'. Off the fragment the two may differ, and here do:
  `GA`'s update reads a plain write, off it at the per-event reading; `GC`'s reads no write, off
  it at every reading, and RC11 rejects `GC` where its form with every source joint accepts it.
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.WeakModels.Extension.JointUpd

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd

/-- RC11 (release sequence `rs11`) with update atomicity among joint sources. -/
abbrev rcJ : Cat Mo Nat Nat Empty := RC11.catJ noGrp (fun _ => 0) RC11.rs11

/-- **RC11 rejects the update whose source is plain** (`GA`). -/
example : ¬ rc11.cons .forbidden GA := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-- **RC11 with update atomicity among joint sources accepts it.** -/
example : rcJ.cons .forbidden GA := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Atomicity stays among joint sources** (`GB`). -/
example : ¬ rcJ.cons .forbidden GB := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-- **The update with no source** (`GC`) is accepted, sourceless reads allowed. -/
example : rcJ.cons .anyValue GC := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **An update cannot read past a write before it in program order** (`GD`). -/
example : ¬ rcJ.cons .forbidden GD := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-- **With the access's group and positions RC11 with update atomicity among joint sources
accepts the events of one access** (`GE`). -/
example : (RC11.catJ pgrp ppos RC11.rs11 : Cat PM Nat Nat Empty).cons .forbidden GE :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- RC11 (release sequence `rs11`) with update atomicity among per-access joint sources. -/
abbrev rcA : Cat PM Nat Nat Empty := RC11.catJ pgrp ppos RC11.rs11 (JointRel.acc pgrp ppos plst)

/-- **Per event the torn update's event at `x` keeps atomicity, and RC11 rejects it**; per
access both events are read in two parts, and it accepts it (`tornU`). -/
example : ¬ (RC11.catJ pgrp ppos RC11.rs11 : Cat PM Nat Nat Empty).cons .anyValue tornU :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : rcA.cons .anyValue tornU := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The incomplete access is read in two parts** (`tornU0`), **and its completion makes
the event at `x` joint** (`tornU1`). -/
example : rcA.cons .forbidden tornU0 := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcA.cons .forbidden tornU1 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Coherence only through updates read in two parts -/

/-- Coherence only (release sequence `rs11`) with update atomicity among joint sources. -/
abbrev cohJ : Cat Mo Nat Nat Empty := Coh.catJ noGrp (fun _ => 0) RC11.rs11

/-- RC11's coherence axioms through updates read in two parts, alone: `cohJ` without its self-read
clause. -/
abbrev cohAxsJ : Cat Mo Nat Nat Empty where
  axs := RC11.cohAxsJ noGrp (fun _ => 0) RC11.rs11
  hb := RC11.hb RC11.rs11

/-- **It accepts what RC11 through such updates accepts** (`GA`, `GC`), by the decision and by
`Coh.cons_of_rc11J`. -/
example : cohJ.cons .forbidden GA := cons_of_check (by decide +kernel) (by decide +kernel)
example : cohJ.cons .anyValue GC := Coh.cons_of_rc11J (cons_of_check (by decide +kernel)
  (by decide +kernel))

/-- **And keeps atomicity among joint sources** (`GB`). -/
example : ¬ cohJ.cons .forbidden GB :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Load buffering**: each thread reads the other thread's later relaxed write. Accepted through
updates read in two parts without no-thin-air, rejected with it (`Coh.rc11J_iff`). -/
abbrev GLB : Gr := mkG [init 2, [.rd .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .wr .rlx 0 1]]
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

example : cohJ.cons .forbidden GLB := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .forbidden GLB :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A plain update reading its own write** (`GSelf`): read in two parts, its read would read its
own later write. RC11's coherence axioms through such updates do not see it on one event; the
self-read clause rejects it, as RC11 does by no-thin-air and coherence-only by update atomicity
(`Coh.rf_irrefl`). -/
abbrev GSelf : Gr := mkG [[.upd .na 0 0 0]] [(⟨0, 0⟩, ⟨0, 0⟩)] []

example : GSelf.Wf := wfB_iff.mp (by decide +kernel)
example : cohAxsJ.cons .forbidden GSelf := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ cohJ.cons .forbidden GSelf :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .forbidden GSelf :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ coh.cons .forbidden GSelf :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per access the torn update is accepted** without no-thin-air as with it (`Coh.cons_acc`). -/
example : (Coh.catJ pgrp ppos RC11.rs11 (JointRel.acc pgrp ppos plst) : Cat PM Nat Nat Empty).cons
    .anyValue tornU := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## A racing update whose source coherence forces

Two acquire-release updates, each racing with the other thread's later plain write to its location,
which is coherence-before it: thread `0` updates `x` then writes `y := 4` plainly; thread `1`
updates `y` then writes `x := 3` plainly. Every atomic access releases and acquires. Under a rule
that gives racing reads some source, both updates race and are revalued, with the logged coherence.
-/

/-- The revaluation where each update reads the plain write coherence-before it: a `po ∪ rf`
cycle. -/
abbrev GRmw : Gr := mkG [[.upd .ar 0 3 1, .wr .na 1 4], [.upd .ar 1 4 2, .wr .na 0 3]]
  [(⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩)] [(⟨1, 1⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩)]

/-- The revaluation where both updates read the initial value. -/
abbrev GRmw0 : Gr := mkG [[.upd .ar 0 0 1, .wr .na 1 4], [.upd .ar 1 0 2, .wr .na 0 3]]
  [] [(⟨1, 1⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩)]

/-- The revaluation where only the update of `y` reads the initial value. -/
abbrev GRmw1 : Gr := mkG [[.upd .ar 0 3 1, .wr .na 1 4], [.upd .ar 1 0 2, .wr .na 0 3]]
  [(⟨0, 0⟩, ⟨1, 1⟩)] [(⟨1, 1⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩)]

/-- **Coherence-only accepts the cyclic revaluation; RC11 rejects it.** -/
example : coh.cons .anyValue GRmw := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rc11.cons .anyValue GRmw :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **With every update atomic among its sources, an update reading the initial value breaks
update atomicity** (the plain write is coherence-before it), and an update reading itself is no
graph coherence-only accepts (`Coh.rf_irrefl`): every revaluation coherence-only accepts is the
cyclic one, so the rule over RC11 rejects the log the rule over coherence-only accepts. -/
example : ¬ coh.cons .anyValue GRmw0 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ coh.cons .anyValue GRmw1 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Through updates read in two parts a plain source is not joint**: both updates may read the
initial value, and that revaluation is acyclic, accepted with and without no-thin-air. -/
example : cohJ.cons .anyValue GRmw0 := cons_of_check (by decide +kernel) (by decide +kernel)
example : rcJ.cons .anyValue GRmw0 := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## A forced racing source through updates read in two parts

`GRmw` with a release write before each update, coherence-before the plain write (`GRmwS`):
thread `0` writes `x := 5` with release, updates `x`, then writes `y := 4` plainly; thread `1`
writes `y := 6` with release, updates `y`, then writes `x := 3` plainly; coherence
`x := 5`, `x := 3`, the update of `x`, and likewise at `y`. Every atomic access releases and
acquires. Through updates read in two parts, per event and per access, the update of `x` cannot
read the initial value (`x := 5` happens before it), cannot read `x := 5` (a joint source, with
`x := 3` between them in coherence: update atomicity), and cannot read itself (the self-read
clause); reading `x := 3`, in two parts, is accepted, and with the same choice at `y` closes a
`po ∪ rf` cycle, which RC11 through such updates rejects. So the rule over coherence-only accepts
a log the rule over RC11 rejects. -/

/-- The revaluation where each update reads the plain write coherence-before it: a `po ∪ rf`
cycle. -/
abbrev GRmwS : Gr := mkG
  [[.wr .rel 0 5, .upd .ar 0 3 1, .wr .na 1 4], [.wr .rel 1 6, .upd .ar 1 4 2, .wr .na 0 3]]
  [(⟨0, 1⟩, ⟨1, 2⟩), (⟨1, 1⟩, ⟨0, 2⟩)]
  [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 1⟩),
   (⟨1, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

/-- The update of `x` reading the initial value. -/
abbrev GRmwSn : Gr := mkG
  [[.wr .rel 0 5, .upd .ar 0 0 1, .wr .na 1 4], [.wr .rel 1 6, .upd .ar 1 4 2, .wr .na 0 3]]
  [(⟨1, 1⟩, ⟨0, 2⟩)]
  [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 1⟩),
   (⟨1, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

/-- The update of `x` reading `x := 5`. -/
abbrev GRmwSs : Gr := mkG
  [[.wr .rel 0 5, .upd .ar 0 5 1, .wr .na 1 4], [.wr .rel 1 6, .upd .ar 1 4 2, .wr .na 0 3]]
  [(⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 2⟩)]
  [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 1⟩),
   (⟨1, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

/-- The update of `x` reading itself. -/
abbrev GRmwSu : Gr := mkG
  [[.wr .rel 0 5, .upd .ar 0 1 1, .wr .na 1 4], [.wr .rel 1 6, .upd .ar 1 4 2, .wr .na 0 3]]
  [(⟨0, 1⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 2⟩)]
  [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 1⟩),
   (⟨1, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

/-- **Per event: coherence-only through updates read in two parts accepts the cyclic
revaluation**, and RC11 through them rejects it. -/
example : cohJ.cons .anyValue GRmwS := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue GRmwS :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per event, every other source of the update of `x` is rejected**: the initial value, the
release write, itself. -/
example : ¬ cohJ.cons .anyValue GRmwSn :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ cohJ.cons .anyValue GRmwSs :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ cohJ.cons .anyValue GRmwSu :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The last event of an access of one event. -/
def plst0 (m : PM) : Bool := m.2.2 == 0

/-- Coherence only through updates read in two parts, per access, every access one event. -/
abbrev cohA1 : Cat PM Nat Nat Empty :=
  Coh.catJ pgrp ppos RC11.rs11 (JointRel.acc pgrp ppos plst0)

/-- RC11 through updates read in two parts, per access, every access one event. -/
abbrev rcA1 : Cat PM Nat Nat Empty :=
  RC11.catJ pgrp ppos RC11.rs11 (JointRel.acc pgrp ppos plst0)

/-- `GRmwS`'s threads, each access its own group, the update of `x` returning `v`. -/
def rmwSThr (v : Nat) : List (List (Lab PM Nat Nat Empty)) :=
  [[.wr (.rel, 0, 0) 0 5, .upd (.ar, 1, 0) 0 v 1, .wr (.na, 2, 0) 1 4],
   [.wr (.rel, 3, 0) 1 6, .upd (.ar, 4, 0) 1 4 2, .wr (.na, 5, 0) 0 3]]

/-- `GRmwS`'s coherence. -/
def rmwSCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 2⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨0, 1⟩),
   (⟨1, 0⟩, ⟨0, 2⟩), (⟨0, 2⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]

/-- **Per access: the cyclic revaluation is accepted** without no-thin-air and rejected with it. -/
example : cohA1.cons .anyValue
    (mkG (rmwSThr 3) [(⟨0, 1⟩, ⟨1, 2⟩), (⟨1, 1⟩, ⟨0, 2⟩)] rmwSCo) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcA1.cons .anyValue
    (mkG (rmwSThr 3) [(⟨0, 1⟩, ⟨1, 2⟩), (⟨1, 1⟩, ⟨0, 2⟩)] rmwSCo) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Per access, every other source of the update of `x` is rejected**: the initial value, the
release write (one whole access, so joint per access too), itself. -/
example : ¬ cohA1.cons .anyValue (mkG (rmwSThr 0) [(⟨1, 1⟩, ⟨0, 2⟩)] rmwSCo) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ cohA1.cons .anyValue
    (mkG (rmwSThr 5) [(⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 2⟩)] rmwSCo) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : ¬ cohA1.cons .anyValue
    (mkG (rmwSThr 1) [(⟨0, 1⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 2⟩)] rmwSCo) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Fitness for a language bound to the model -/

/-- **Coherence-only through updates read in two parts is fit on whole runs**, per event
(`Coh.fitWJ`); RC11 through them is fit in order (`RC11.fitJ`); so are both without them
(`Coh.fitW`, `RC11.fit`). -/
example : (Coh.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 :
    SplitModel Mo Nat Nat Empty).FitW (fun _ => 0) := Coh.fitWJ RC11.rs11_loops
example : (RC11.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 :
    SplitModel Mo Nat Nat Empty).Fit (fun _ => 0) := RC11.fitJ RC11.rs11_loops
example : (Coh.splitInit (fun _ => 0) RC11.rs20 : SplitModel Mo Nat Nat Empty).FitW (fun _ => 0) :=
  Coh.fitW RC11.rs20_loops
example : (RC11.splitInit (fun _ => 0) RC11.rs11 : SplitModel Mo Nat Nat Empty).Fit (fun _ => 0) :=
  RC11.fit RC11.rs11_loops

/-! ## Every source joint -/

/-- RC11 (release sequence `rs11`) with every source joint. -/
abbrev rcAny : Cat Mo Nat Nat Empty := RC11.catJ noGrp (fun _ => 0) RC11.rs11 .any

/-- Coherence-only (release sequence `rs11`) with every source joint. -/
abbrev cohAny : Cat Mo Nat Nat Empty := Coh.catJ noGrp (fun _ => 0) RC11.rs11 .any

/-- **Every source joint: an update keeps atomicity towards a plain source** (`GA`), which the
per-event reading reads in two parts. -/
example : ¬ rcAny.cons .forbidden GA := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)
example : ¬ cohAny.cons .forbidden GA := not_cons_of_check (by decide +kernel) (by decide +kernel)
  (by decide +kernel)

/-- **An update with no source is still read in two parts** (`GC`). -/
example : rcAny.cons .anyValue GC := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Every source joint is bounded**, so coherence-only through it is fit on whole runs and RC11
through it in order. -/
example : (Coh.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs20 .any :
    SplitModel Mo Nat Nat Empty).FitW (fun _ => 0) := Coh.fitWJ RC11.rs20_loops JointRel.any_bounded
example : (RC11.splitInitJ noGrp (fun _ => 0) (fun _ => 0) RC11.rs11 .any :
    SplitModel Mo Nat Nat Empty).Fit (fun _ => 0) := RC11.fitJ RC11.rs11_loops JointRel.any_bounded

/-! ## Where every update has a joint source -/

/-- `GB` is well formed, as the iffs require. -/
theorem GB_wf : GB.Wf := wfB_iff.mp (by decide +kernel)

/-- `GB`'s one update reads the relaxed `x := 2`, a joint source. -/
theorem GB_allJoint : (JointRel.event : JointRel Mo Nat Nat Empty).AllJoint GB := by
  rintro ⟨t, i⟩ ⟨l, hl, hU⟩
  rcases t with _ | _ | t <;> rcases i with _ | _ | i <;>
    simp [Graph.lab, GB, mkG] at hl <;> subst hl <;> simp [Lab.isU] at hU
  exact ⟨⟨0, 0⟩, by decide, _, _, rfl, rfl, by decide⟩

/-- `GA`'s update reads the plain `x := 1`, no joint source. -/
theorem GA_not_allJoint : ¬ (JointRel.event : JointRel Mo Nat Nat Empty).AllJoint GA := by
  intro h
  obtain ⟨s, hs, la, lb, hla, hlb, hj⟩ := h ⟨1, 0⟩ ⟨_, rfl, rfl⟩
  obtain rfl : s = ⟨0, 0⟩ := Option.some.inj (hs.symm.trans (by decide))
  simp [Graph.lab, GA, mkG] at hla hlb
  subst hla hlb
  exact absurd hj (by decide)

/-- **Where every update has a joint source, RC11 and coherence-only agree with their forms through
updates read in two parts** (`RC11.cons_iff_catJ_of_joint`, `Coh.cons_iff_catJ_of_joint`): on
`GB` the forms' verdicts are the models'. -/
example : ¬ rc11.cons .forbidden GB := fun h =>
  (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) :
    ¬ rcJ.cons .forbidden GB) ((RC11.cons_iff_catJ_of_joint GB_wf GB_allJoint).mp h)
example : ¬ coh.cons .forbidden GB := fun h =>
  (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) :
    ¬ cohJ.cons .forbidden GB) ((Coh.cons_iff_catJ_of_joint GB_wf GB_allJoint).mp h)

/-- **The models' rejections carry to their forms** (the iffs from the forms to the models,
`RC11.cons_of_catJ`, `Coh.cons_of_catJ`): RC11 and coherence-only reject `GB`, so their forms
through updates read in two parts do. -/
example : ¬ rcJ.cons .forbidden GB := fun h =>
  (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) :
    ¬ rc11.cons .forbidden GB) ((RC11.cons_iff_catJ_of_joint GB_wf GB_allJoint).mpr h)
example : ¬ cohJ.cons .forbidden GB := fun h =>
  (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) :
    ¬ coh.cons .forbidden GB) ((Coh.cons_iff_catJ_of_joint GB_wf GB_allJoint).mpr h)

/-- **Off those graphs they may differ, and on `GA` do**: RC11 rejects `GA`, whose update reads a
plain write, and its form through updates read in two parts accepts it. -/
example : ¬ (rc11.cons .forbidden GA ↔ rcJ.cons .forbidden GA) := fun h =>
  (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) :
    ¬ rc11.cons .forbidden GA) (h.mpr (cons_of_check (by decide +kernel) (by decide +kernel)))


/-- **An update that reads no write is off the fragment at every reading** (`GC`), every source
joint included: it has no source. -/
theorem GC_not_allJoint : ¬ (JointRel.any : JointRel Mo Nat Nat Empty).AllJoint GC := by
  intro h
  obtain ⟨s, hs, -⟩ := h ⟨1, 0⟩ ⟨_, rfl, rfl⟩
  have hn : GC.rf ⟨1, 0⟩ = none := by decide
  rw [hn] at hs
  cases hs

/-- **Off the fragment at every reading, RC11 and its form may differ, and on `GC` do**: RC11
rejects the update that reads the initial value coherence-after `x := 2`, and its form with every
source joint accepts it, the update read in two parts. -/
example : ¬ (rc11.cons .anyValue GC ↔ rcAny.cons .anyValue GC) := fun h =>
  (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) :
    ¬ rc11.cons .anyValue GC) (h.mpr (cons_of_check (by decide +kernel) (by decide +kernel)))

end FVM.Tests.Memory.WeakModels.Extension.JointUpd
