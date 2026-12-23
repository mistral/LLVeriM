import FVM.Libraries.Memory.Binding.DRF.LockRv
import FVM.Libraries.Concurrency.Graph.NoLeave

/-!
# DRF-SC under the race rule

**If the executions of a program under the race rule that are SC but at their gate reads have no
race of either kind, then an execution of it that RC11 accepts under the rule, in the general
fragment of locks, whose atomic accesses to ordered locations are ordered, has none (gate reads
included), so no read of it gets the rule's value; its ordered locations are ordered, RC11 accepts
it, and it is SC on the events that are not gate reads** (`drf_sc_ruleA`). For a binding to RC11,
over the label functions of any set of logs (`Binding.drf_sc_ruleAOf`); for a program's behaviours,
judged letter-first (`Binding.drf_sc_ruleAT`) or as a whole (`Binding.drf_sc_ruleAW`); and for the
logs of its runs with each faulting move judged by a judge (`Binding.drf_sc_ruleAJ`), the safety
judgement's (`RunJ` at `Judge.ubAlways`, `ReportsJ` at `Judge.ubAlways`) included
(`Binding.drf_sc_ruleAU`). Conversely a log SC accepts under the rule, RC11 accepts
(`Binding.wcons_of_sc`). Races of either kind are counted, and the execution's apart-freedom is
concluded, not assumed.

**Over coherence-only.** The theorem holds for executions that coherence-only accepts under the
rule (`drf_sc_ruleA_coh`; `Binding.drf_sc_ruleAOf_coh` and its `T`, `W`, `J`, `U` forms, for a
binding whose model accepts only graphs coherence-only accepts, `hm`): the witness and DRF-SC with
locks on one graph read coherence and the absence of self-reads, not no-thin-air
(`Coh.rf_irrefl`). RC11's forms are its corollaries (`InitConv.coh_of_rc11`), with RC11's
consistency of the execution concluded from the rule's on a graph with no racing read.

One theorem covers what the theorem's parameters set:
* **the fragment** (`ord`, `gate`): the fragment where every synchronising event is SC is the case
  with no ordered location and no gate read (`Graph.ScModes.lockModes`, `ordFree_none`), where the
  hypothesis over SC executions (`ScRuleFreeA` at `InitConv.ScOnO`) gives the one with gate reads
  (`ScRuleFreeA.gateFree`) and SC on the kept events is SC (`InitConv.scOn_none_iff`). Locks and
  flags widen it by ordered locations (`FVM.Libraries.Memory.Binding.DRF.Lock`), whose atomic
  accesses are ordered for locks built from updates (`Graph.OrdUpd.ordFree_ruleA`) and for locations
  written once after their initial value (`Graph.OrdOnce.ordFreeAtomic`,
  `FVM.Libraries.Memory.Binding.DRF.LockChain`), and by gate reads, which stay in the race judgement
  and leave the SC check (`FVM.Libraries.Memory.Binding.DRF.LockRv`);
* **the convention for the initial state** (`InitConv`): sourceless reads following a rule, the
  model `RC11.split src rs`, or reading the initial values, `RC11.splitInit init rs`;
* **apart atomics**: the hypothesis counts apart races; for a program with no apart atomics, the
  one over data races only gives it (`ScRuleFree.noApart`, `ScRuleGateFree.noApart`,
  `Binding.ScRuleFree.logLabsNoApart`).

**The proof** re-chooses the execution's coherence order (`Graph.RaceValOk.scOn_setCo_lock`,
`FVM.Libraries.Memory.Binding.DRF.LockRv`): the result is an execution SC accepts under the rule on
its kept events but for the causal axiom, with the execution's races, and the execution keeps the
axiom of its coherence-only revaluation, so the hypothesis makes it race-free. With no race, no
read gets the rule's value, the rule is the model (`Graph.raceValOk_iff`), the order of the atomic
accesses and race freedom order the ordered locations (`Graph.OrdFreeAtomic.ordFree`), and DRF-SC
with locks on one graph (`drf_sc_lockA`) gives SC on the kept events.

**The causal axiom of the execution, not of its revaluation.** The hypothesis (`ScRuleGateFreeA`,
`ScRuleFreeA`, `ScRuleFree`) asks the causal axiom of the execution under the rule, whose racing
reads take no write, and SC but for the axiom of its revaluation. A racing read's revalued source
only lets SC judge the rest of the graph; SC's order may leave it no source but a write of a
thread spawned unordered after it, which the axiom forbids, so the hypothesis over the
revaluations SC accepts with the axiom can be vacuous on a racy execution's labels
(`FVM.Tests.Memory.Binding.DRF.Cau`). For a program with no causal edge the two hypotheses agree.
Without the axiom at all the hypothesis would range over executions whose reads take writes made
after them, and fail on some programs it holds of (`FVM.Tests.Memory.Binding.DRF.Cau`).

**Executions the model accepts.** `ScRuleGateFreeA` also asks that the rule's model accept the
execution under the rule, with some coherence order, since the witness re-chooses it. SC but for
the causal axiom explains executions the model rejects, such as one whose agent writes plainly
only after an SC read that the model's partial SC order forbids; without the premise the hypothesis
fails on that race-free program (`FVM.Tests.Memory.Binding.DRF.Cau`, `bad_hyp`). With it the
hypothesis holds of every program the model makes race-free (`ScRuleGateFreeA.of_model`); the
forms with no gate read (`ScRuleFreeA.gateFree`) lack it.

**What an instance's binding has to provide**:
* **the fragment** (`Graph.LockModes`): every access or fence whose mode is atomic, releasing or
  acquiring is SC or accesses an ordered location, with `ScLaws` for the SC modes; gate reads are
  reads of ordered locations;
* **the order** of the atomic accesses to ordered locations, from the execution's consistency
  under the rule (`hord`);
* **a model of RC11's shape**: `RC11.split src rs` or `RC11.splitInit init rs`, or one inside
  coherence-only under the convention (`InitConv.coh`), over a release sequence with `RsLock` and
  `RsRule` (C++11's and C++20's: `rs11_lock`, `rs20_lock`,
  `rs11_rule`, `rs20_rule`);
* **the rule's label** `ok` (`Lab.ReadsVal p` for a poison value `p`); under
  `Sourceless.forbidden`, a write that happens before each racing read (an initialising write);
* **the labels of its programs' runs** over which the hypothesis ranges
  (`FVM.Libraries.Memory.Binding.DRF.Binding`): those judged letter-first (`Binding.RunLabsT`), or
  those continued arbitrarily after UB (`Binding.RunLabs`), for which it fails for some race-free
  programs. A hypothesis over the runs SC accepts (logs, with their sources and coherence keys)
  would need the decoder to offer every coherence order, which `Binding.Lawful` does not ask.

**Outside the theorem.** An execution with no racing read needs no order of its ordered locations:
the prefix route gives it from the program's SC executions (`drf_sc_lockRuleA`,
`FVM.Libraries.Memory.Binding.DRF.LockRule`; RC11 only, since it picks a `po ∪ rf`-maximal event).
Not covered: possibly infinite runs; models outside coherence-only's shape; release and acquire
accesses outside the ordered locations, where store buffering is race-free and not SC; and, for a
program with causal edges, whether the race freedom of its SC executions alone, the causal axiom
asked of their revaluations, suffices: over one set of labels it does not, that hypothesis being
vacuous on a racy execution's labels (`FVM.Tests.Memory.Binding.DRF.Cau`, `cauR`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## The convention for the initial state -/

/-- **The convention for the initial state** (docs: graphs and models, "The initial state"):
sourceless reads follow a rule (`src`; with an initialising thread, whose writes are events,
`Sourceless.forbidden`), or return the initial value of their location (`init`). -/
inductive InitConv (X V : Type) where
  /-- sourceless reads follow the rule `s` -/
  | src (s : Sourceless)
  /-- sourceless reads return the initial value `init x` of their location `x` -/
  | init (init : X → V)

namespace InitConv

/-- The rule for sourceless reads: `anyValue` under initial values. -/
def srcOf : InitConv X V → Sourceless
  | .src s => s
  | .init _ => .anyValue

/-- What the convention asks of a graph besides the rule: under initial values, a sourceless read
returns its location's. -/
def Ok : InitConv X V → Graph Md X V O → Prop
  | .src _ => fun _ => True
  | .init f => Graph.InitVal f

/-- **SC on the kept events, under the convention.** -/
def ScOn (i : InitConv X V) (keep : Eid → Prop) (G : Graph Md X V O) : Prop :=
  G.ScOn i.srcOf keep ∧ i.Ok G

/-- **SC on the kept events under the convention, but for the causal axiom.** -/
def ScOnO (i : InitConv X V) (keep : Eid → Prop) (G : Graph Md X V O) : Prop :=
  G.ScOnO i.srcOf keep ∧ i.Ok G

/-- **SC under the convention.** -/
abbrev sc (i : InitConv X V) : SplitModel Md X V O :=
  match i with
  | .src s => SC.split s
  | .init f => SC.splitInit f

section Models
variable [ModeClass Md] [DecidableEq X]

/-- **RC11 under the convention**, over the release sequence `rs`. -/
abbrev rc11 (i : InitConv X V) (rs : RE Md X V O) : SplitModel Md X V O :=
  match i with
  | .src s => RC11.split s rs
  | .init f => RC11.splitInit f rs

variable {i : InitConv X V} {rs : RE Md X V O} {G : Graph Md X V O}

/-- **Coherence-only under the convention**, over the release sequence `rs`
(`FVM.Libraries.Memory.WeakModels.Coh`). -/
abbrev coh (i : InitConv X V) (rs : RE Md X V O) : SplitModel Md X V O :=
  match i with
  | .src s => .ofCat s (Coh.cat rs) trueFin
  | .init f => Coh.splitInit f rs

/-- RC11 under the convention is RC11-consistency with its rule for sourceless reads. -/
theorem rc11_cat (h : (i.rc11 rs).cons G) : (RC11.cat rs).cons i.srcOf G := by
  cases i with
  | src s => exact h.1
  | init f => exact h.1.1

/-- RC11 under the convention reads the initial values it asks. -/
theorem ok_of_rc11 (h : (i.rc11 rs).cons G) : i.Ok G := by
  cases i with
  | src s => trivial
  | init f => exact h.1.2

/-- Coherence-only under the convention is coherence-only consistency with its rule for sourceless
reads. -/
theorem coh_cat (h : (i.coh rs).cons G) : (Coh.cat rs).cons i.srcOf G := by
  cases i with
  | src s => exact h.1
  | init f => exact h.1.1

/-- Coherence-only under the convention reads the initial values it asks. -/
theorem ok_of_coh (h : (i.coh rs).cons G) : i.Ok G := by
  cases i with
  | src s => trivial
  | init f => exact h.1.2

/-- **RC11 under the convention is inside coherence-only under it** (`Coh.of_rc11`). -/
theorem coh_of_rc11 (h : (i.rc11 rs).cons G) : (i.coh rs).cons G := by
  cases i with
  | src s => exact ⟨Coh.of_rc11 h.1, trivial⟩
  | init f => exact ⟨⟨Coh.of_rc11 h.1.1, h.1.2⟩, trivial⟩

/-- RC11 under the convention reads only events. -/
theorem readsEvents_rc11 (i : InitConv X V) (rs : RE Md X V O) :
    ReadsEvents (i.rc11 rs).cons := by
  cases i with
  | src s => exact readsEvents_ofCat s _
  | init f => exact Cat.readsEvents_init f .anyValue _

/-- Coherence-only under the convention reads only events. -/
theorem readsEvents_coh (i : InitConv X V) (rs : RE Md X V O) :
    ReadsEvents (i.coh rs).cons := by
  cases i with
  | src s => exact readsEvents_ofCat s _
  | init f => exact Coh.readsEvents f rs

omit [ModeClass Md] in
/-- SC under the convention reads only events. -/
theorem readsEvents_sc (i : InitConv X V) : ReadsEvents (i.sc : SplitModel Md X V O).cons := by
  cases i with
  | src s => exact readsEvents_ofCat s _
  | init f => exact Cat.readsEvents_init f .anyValue _

omit [ModeClass Md] [DecidableEq X] in
/-- **With every event kept, SC on the kept events is SC under the convention.** -/
theorem scOn_none_iff :
    i.ScOn (fun e => ¬ (fun (_ : Eid) => False) e) G ↔ (i.sc : SplitModel Md X V O).cons G := by
  cases i with
  | src s =>
    exact ⟨fun h => ⟨scOn_true_iff.mp h.1, trivial⟩, fun h => ⟨scOn_true_iff.mpr h.1, trivial⟩⟩
  | init f =>
    exact ⟨fun h => ⟨⟨scOn_true_iff.mp h.1, h.2⟩, trivial⟩,
      fun h => ⟨scOn_true_iff.mpr h.1.1, h.1.2⟩⟩

/-- **SC under the convention is inside RC11 under it.** -/
theorem rc11_of_sc (hrs : RsOk rs) (h : (i.sc : SplitModel Md X V O).cons G) :
    (i.rc11 rs).cons G := by
  cases i with
  | src s => exact ⟨FVM.Memory.Binding.rc11_of_sc hrs.back h.1, trivial⟩
  | init f => exact ⟨⟨FVM.Memory.Binding.rc11_of_sc hrs.back h.1.1, h.1.2⟩, trivial⟩

end Models

end InitConv

/-! ## The hypothesis -/

section Hyp
variable [ModeClass Md] [DecidableEq X] {rs : RE Md X V O} {ok : Lab Md X V O → Prop}

/-- **The executions of a program under the race rule that are SC but at their gate reads have no
race of either kind**: every well-formed graph with the labels of one of its runs (`P`) that SC
accepts under the rule and the convention `i` on the events that are not gate reads of that run
(`gate`, a function of the run's labels) but for the causal axiom, which the graph keeps (the axiom
is asked of the execution, whose racing reads take no write: `ScRuleFree`), and that the rule's
model `M` accepts under the rule with some coherence order, races measured with RC11's
happens-before over `rs` and gate reads included, has no data race and no apart race.

The last premise keeps out executions SC explains but the model does not: without it the
hypothesis fails on a program race-free under RC11 and SC whose agent writes, plainly, only after
an SC read the model's partial SC order forbids (`FVM.Tests.Memory.Binding.DRF.Cau`, `badH`). The
coherence order is free since the witness of DRF-SC re-chooses it, and races read none. -/
def ScRuleGateFreeA (P : (Eid → Option (Lab Md X V O)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (i : InitConv X V) (rs : RE Md X V O)
    (ok : Lab Md X V O → Prop) (M : Graph Md X V O → Prop) : Prop :=
  ∀ H : Graph Md X V O, P H.lab → H.Wf →
    H.RaceValOk (i.ScOnO (fun e => ¬ gate H.lab e)) ((RC11.hb rs).den H) ok →
      (Cat.causalAx : Ax Md X V O).holds H →
      (∃ c, (H.setCo c).Wf ∧ (H.setCo c).RaceValOk M ((RC11.hb rs).den (H.setCo c)) ok) →
        H.RaceFreeA rs

omit [DecidableEq X] in
/-- **The hypothesis holds of every program whose executions the model accepts under the rule are
race-free**: an execution in its range is, with another coherence order, one the model accepts,
and races read no coherence (`raceFreeA_setCo`). So it asks no more than the model's race
freedom; what DRF-SC adds is that only the executions SC also explains need checking. -/
theorem ScRuleGateFreeA.of_model {P : (Eid → Option (Lab Md X V O)) → Prop}
    {gate : (Eid → Option (Lab Md X V O)) → Eid → Prop} {i : InitConv X V}
    {M : Graph Md X V O → Prop} (hst : RsRule rs)
    (h : ∀ H : Graph Md X V O, P H.lab → H.Wf → H.RaceValOk M ((RC11.hb rs).den H) ok →
      H.RaceFreeA rs) :
    ScRuleGateFreeA P gate i rs ok M :=
  fun _ hP _ _ _ ⟨c, hWc, hc⟩ => (raceFreeA_setCo hst.rfOnly c).mp (h _ hP hWc hc)

omit [DecidableEq X] in
/-- **With no gate read, the hypothesis is that over SC executions** (`ScRuleFreeA`), SC under the
convention but for the causal axiom, which the execution keeps. -/
theorem ScRuleFreeA.gateFree {P : (Eid → Option (Lab Md X V O)) → Prop} {i : InitConv X V}
    {M : Graph Md X V O → Prop} (h : ScRuleFreeA P (i.ScOnO fun _ => True) rs ok) :
    ScRuleGateFreeA P (fun _ _ => False) i rs ok M :=
  fun H hP hW hok hc _ => h H hP hW (hok.mono fun _ h => ⟨⟨h.1.1, h.1.2.1,
    Acyclic.mono (fun _ _ h => ⟨not_false, not_false, h.2.2⟩) h.1.2.2.1, h.1.2.2.2⟩, h.2⟩) hc

omit [DecidableEq X] in
/-- **With no causal edge, the hypothesis over SC executions gives the one over executions SC
accepts but for the causal axiom**: the execution and its revaluation have no causal edge, so the
axiom holds of both (`Cat.causalAx_holds_of`). -/
theorem ScRuleFreeA.scOnO_of_sc {P : (Eid → Option (Lab Md X V O)) → Prop} {i : InitConv X V}
    (hnc : ∀ H : Graph Md X V O, P H.lab → ∀ a b, ¬ H.cau a b)
    (h : ScRuleFreeA P (i.sc : SplitModel Md X V O).cons rs ok) :
    ScRuleFreeA P (i.ScOnO fun _ => True) rs ok := by
  intro H hP hW hok hc
  obtain ⟨hrr, H', hW', hrev, hon⟩ := hok
  refine h H hP hW ⟨hrr, H', hW', hrev, ?_⟩ hc
  have hsame := SameButRval.of_revalAt hrev
  have hca : (Cat.causalAx : Ax Md X V O).holds H' :=
    Cat.causalAx_holds_of fun a b hab => hnc H hP a b ((hsame.cau_iff a b).mp hab)
  refine InitConv.scOn_none_iff.mp ⟨Graph.scOn_iff.mpr ⟨?_, hca⟩, hon.2⟩
  exact ⟨hon.1.1, hon.1.2.1,
    Acyclic.mono (fun _ _ h => ⟨trivial, trivial, h.2.2⟩) hon.1.2.2.1, hon.1.2.2.2⟩

omit [DecidableEq X] in
/-- **The same when the threads end.** Provisional: no language uses it yet
(`FVM.Libraries.Concurrency.Graph.NoLeave`). With every graph of the label functions meeting
`Graph.NoLeave` (no unsynchronised spawn, no detach, no leave of a phase at which an unsynchronised
arrival is logged, and none of the first phase an unsynchronised drop counts in: for a drop logged
at `n`, a phase `m ≥ n` whose leaves follow the drops logged from a phase `k ≤ n` on; a thread that
drops from its barriers after its last phase meets it), the graphs have no causal edge
(`Graph.cau_empty_of_noLeave`), though their thread ends are labels that order only causally. An
unsynchronised arrival at a phase or meeting that is then left, a thread's end or not, breaks
`Graph.NoLeave`. -/
theorem ScRuleFreeA.scOnO_of_sc_noLeave {P : (Eid → Option (Lab Md X V O)) → Prop}
    {i : InitConv X V} (hnl : ∀ H : Graph Md X V O, P H.lab → H.NoLeave)
    (h : ScRuleFreeA P (i.sc : SplitModel Md X V O).cons rs ok) :
    ScRuleFreeA P (i.ScOnO fun _ => True) rs ok :=
  scOnO_of_sc (fun H hP => Graph.cau_empty_of_noLeave (hnl H hP)) h

omit [ModeClass Md] in
/-- **The graph of a log meets `Graph.NoLeave` when the log's labels do.** Provisional: no language
uses it yet (`FVM.Libraries.Concurrency.Graph.NoLeave`). The labels are those of its events
(`Binding.lab`), and `Graph.NoLeaveLabs` over them asks no unsynchronised spawn, no detach, no event
leaving a phase at which an event arrives unsynchronised, and none leaving the first phase an
unsynchronised drop counts in: for a drop logged at `n`, a phase `m ≥ n` whose leaves follow the
drops logged from a phase `k ≤ n` on. -/
theorem Binding.graph_noLeave {Q : Type → Type} {Err E : Type} (b : Binding Q Err E Md X V O)
    {L : List (Ev E (Access X V b.AMd))}
    (h : Graph.NoLeaveLabs fun l => ∃ e ∈ L, b.lab e = some l) : (b.graph L).NoLeave :=
  Graph.NoLeave.of_labs h fun _ _ he => by
    obtain ⟨q, hq, hl⟩ := lab_poolGraph_mem _ _ _ he
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact ⟨e, he, hl⟩

omit [DecidableEq X] in
/-- **The hypothesis over executions SC accepts but for the causal axiom gives the one over SC
executions**: SC's revaluation keeps the axiom, which the execution then keeps
(`Graph.RevalAt.causalAx`). The converse fails with causal edges: SC's hypothesis may be vacuous on
a racy execution's labels (`FVM.Tests.Memory.Binding.DRF.Cau`, `cauR`). -/
theorem ScRuleFreeA.sc_of_scOnO {P : (Eid → Option (Lab Md X V O)) → Prop} {i : InitConv X V}
    (h : ScRuleFreeA P (i.ScOnO fun _ => True) rs ok) :
    ScRuleFreeA P (i.sc : SplitModel Md X V O).cons rs ok := by
  intro H hP hW hok _
  obtain ⟨hrr, H', hW', hrev, hon⟩ := hok
  have hon' := InitConv.scOn_none_iff.mpr hon
  have hs := Graph.scOn_iff.mp hon'.1
  refine h H hP hW ⟨hrr, H', hW', hrev, ⟨?_, hon'.2⟩⟩
    (RevalAt.causalAx hrev (fun r hr => (hrr r hr).1) hs.2)
  exact ⟨hs.1.1, hs.1.2.1,
    Acyclic.mono (fun _ _ h => ⟨not_false, not_false, h.2.2⟩) hs.1.2.2.1, hs.1.2.2.2⟩

/-- **The hypothesis of `drf_sc_ruleA` with no gate read gives the one over SC executions**: an
execution SC accepts under the rule is one RC11 accepts under it (`InitConv.rc11_of_sc`), with its
own coherence order, keeps the causal axiom (`Graph.RevalAt.causalAx`), and has a revaluation SC
accepts but for the axiom. So a program whose SC executions race fails it. -/
theorem ScRuleGateFreeA.sc {P : (Eid → Option (Lab Md X V O)) → Prop} {i : InitConv X V}
    (hrs : RsOk rs) (h : ScRuleGateFreeA P (fun _ _ => False) i rs ok (i.rc11 rs).cons) :
    ScRuleFreeA P (i.sc : SplitModel Md X V O).cons rs ok := by
  intro H hP hW hok _
  obtain ⟨hrr, H', hW', hrev, hon⟩ := hok
  have hon' := InitConv.scOn_none_iff.mpr hon
  have hs := Graph.scOn_iff.mp hon'.1
  refine h H hP hW ⟨hrr, H', hW', hrev, ⟨?_, hon'.2⟩⟩
    (RevalAt.causalAx hrev (fun r hr => (hrr r hr).1) hs.2)
    ⟨H.co, hW, hrr, H', hW', hrev, InitConv.rc11_of_sc hrs hon⟩
  exact ⟨hs.1.1, hs.1.2.1,
    Acyclic.mono (fun _ _ h => ⟨not_false, not_false, h.2.2⟩) hs.1.2.2.1, hs.1.2.2.2⟩

omit [DecidableEq X] in
/-- **Race-free SC-but-at-gate-reads executions with no apart atomics have no race of either
kind** (`RaceFree.raceFreeA`). -/
theorem ScRuleGateFree.noApart {P : (Eid → Option (Lab Md X V O)) → Prop}
    {gate : (Eid → Option (Lab Md X V O)) → Eid → Prop} {src : Sourceless}
    {M : Graph Md X V O → Prop} (h : ScRuleGateFree P gate src rs ok) :
    ScRuleGateFreeA (fun L => P L ∧ LabNoApartAtomics L) gate (.src src) rs ok M :=
  fun H hH hW hok hc _ => (h H hH.1 hW (hok.mono fun _ h => h.1) hc).raceFreeA hH.2

end Hyp

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## DRF-SC under the race rule -/

section Rule
variable [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {ord : X → Bool}
  {ok : Lab Md X V O → Prop}

/-- **Under the race rule, an execution of the general fragment of locks whose atomic accesses to
ordered locations are ordered, that coherence-only accepts under the convention (RC11 among them,
`InitConv.coh_of_rc11`), is SC on its kept events under the convention once its coherence order is
re-chosen**, but for the causal axiom, which it keeps. -/
theorem Graph.RaceValOk.scOnConv_setCo (i : InitConv X V) {gate : Eid → Prop} (hrs : RsOk rs)
    (hst : RsRule rs) {G : Graph Md X V O} (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hord : G.OrdFreeAtomic rs ord gate)
    (h : G.RaceValOk (i.coh rs).cons ((RC11.hb rs).den G) ok)
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    ∃ c : Rel, (G.setCo c).Wf ∧ (G.setCo c).RaceValOk (i.ScOnO fun e => ¬ gate e)
      ((RC11.hb rs).den (G.setCo c)) ok ∧ (Cat.causalAx : Ax Md X V O).holds (G.setCo c) := by
  cases i with
  | src s =>
    obtain ⟨c, hW, hok, hca⟩ :=
      (h.mono fun _ h => h.1).scOn_setCo_lock hrs hst hG hsync hord hsrc
    exact ⟨c, hW, hok.mono fun _ h => ⟨h, trivial⟩, hca⟩
  | init f => exact h.scOnInit_setCo_lock hrs hst hG hsync hord

end Rule

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

section Rule
variable [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {ord : X → Bool}
  {ok : Lab Md X V O → Prop}

/-- **DRF-SC under the race rule, over coherence-only**: if the program's executions under the rule
that are SC but at their gate reads (`gate L` for the label function `L`) have no race of either
kind, an execution of it that coherence-only accepts under the rule and the convention `i` (RC11's
among them, `InitConv.coh_of_rc11`), in the general fragment of locks (`Graph.LockModes`), whose
atomic accesses to ordered locations are ordered, has none (gate reads included), so no read of it
gets the rule's value; its ordered locations are ordered, coherence-only accepts it, and it is SC
on the events that are not gate reads. The witness re-chooses the coherence order
(`Graph.RaceValOk.scOn_setCo_lock`), which needs coherence and no self-read, not no-thin-air; the
execution keeps the causal axiom of its revaluation. Under `Sourceless.forbidden` each racing read
needs a write
that happens before it (`hsrc`). -/
theorem drf_sc_ruleA_coh (i : InitConv X V) (P : (Eid → Option (Lab Md X V O)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (hrs : RsLock rs) (hst : RsRule rs)
    {M : Graph Md X V O → Prop} (hM : ∀ H, M H → (i.coh rs).cons H)
    (hdrf : ScRuleGateFreeA P gate i rs ok M) {G : Graph Md X V O} (hP : P G.lab) (hG : G.Wf)
    (hc : G.RaceValOk M ((RC11.hb rs).den G) ok)
    (hsync : G.LockModes ord (gate G.lab)) (hord : G.OrdFreeAtomic rs ord (gate G.lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    G.RaceFreeA rs ∧ G.OrdFree rs ord (gate G.lab) ∧
      (∀ r, ¬ G.RacyRead ((RC11.hb rs).den G) r) ∧ (i.coh rs).cons G ∧
      i.ScOn (fun e => ¬ gate G.lab e) G := by
  have hc' := hc.mono hM
  have hfree : G.RaceFreeA rs := by
    obtain ⟨c, hW, hok, hca⟩ := hc'.scOnConv_setCo i hrs.toRsOk hst hG hsync hord hsrc
    exact (raceFreeA_setCo hst.rfOnly c).mp (hdrf _ hP hW hok hca ⟨G.co, hG, hc⟩)
  have hno := hfree.raceFree.not_racyRead_of hfree.apartFree
  have hord' := hord.ordFree hfree.raceFree
  have hcc := (raceValOk_iff (InitConv.readsEvents_coh i rs) hG hno).mp hc'
  exact ⟨hfree, hord', hno, hcc, drf_sc_lockA hrs hG (InitConv.coh_cat hcc) hsync hord'
    hfree.raceFree hfree.rfApartFree, InitConv.ok_of_coh hcc⟩

/-- **DRF-SC under the race rule**: if the program's executions under the rule that are SC but at
their gate reads (`gate L` for the label function `L`) have no race of either kind, an execution
of it that RC11 accepts under the rule and the convention `i`, in the general fragment of locks
(`Graph.LockModes`), whose atomic accesses to ordered locations are ordered, has none (gate reads
included), so no read of it gets the rule's value; its ordered locations are ordered, RC11 accepts
it, and it is SC on the events that are not gate reads. With no ordered location and no gate read
this is DRF-SC for the fragment where every synchronising event is SC (`Graph.ScModes.lockModes`,
`ScRuleFreeA.gateFree`, `InitConv.scOn_none_iff`). A gate read is a real access, whose value only
decides whether its thread retries. Under `Sourceless.forbidden` each racing read needs a write
that happens before it (`hsrc`). The release sequence needs `RsLock` (its reads-from steps end at
writes, so gate reads are not on it) where the forms for the fragment with every synchronising
event SC took `RsOk`; C++11's and C++20's have it (`rs11_lock`, `rs20_lock`). -/
theorem drf_sc_ruleA (i : InitConv X V) (P : (Eid → Option (Lab Md X V O)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA P gate i rs ok (i.rc11 rs).cons) {G : Graph Md X V O} (hP : P G.lab)
    (hG : G.Wf) (hc : G.RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den G) ok)
    (hsync : G.LockModes ord (gate G.lab)) (hord : G.OrdFreeAtomic rs ord (gate G.lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    G.RaceFreeA rs ∧ G.OrdFree rs ord (gate G.lab) ∧
      (∀ r, ¬ G.RacyRead ((RC11.hb rs).den G) r) ∧ (i.rc11 rs).cons G ∧
      i.ScOn (fun e => ¬ gate G.lab e) G := by
  obtain ⟨hfree, hord', hno, -, hsc⟩ := drf_sc_ruleA_coh i P gate hrs hst
    (fun _ => InitConv.coh_of_rc11) hdrf hP hG hc hsync hord hsrc
  exact ⟨hfree, hord', hno, (raceValOk_iff (InitConv.readsEvents_rc11 i rs) hG hno).mp hc, hsc⟩

end Rule

/-! ## For a binding's logs and behaviours -/

namespace Binding
variable {Q : Type → Type} {Err E : Type} [ModeClass Md] [DecidableEq X]
  {b : Binding Q Err E Md X V O} {C R : Type} {p : RProg Q C R}
  {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
  {L : List (Ev E (Access X V b.AMd))} {β : Behaviour Err} {rs : RE Md X V O}
  {ok : Lab Md X V O → Prop} {ord : X → Bool}

/-- **A log SC accepts under the race rule, RC11 accepts under it**, for a binding to RC11 under
the convention `i`. -/
theorem wcons_of_sc (i : InitConv X V) (hm : b.model = i.rc11 rs) (hrs : RsOk rs)
    (h : b.CG ((i.sc : SplitModel Md X V O).raceVal rs ok).toModel L) :
    (b.raceVal rs ok).WCons L :=
  raceVal_wcons.mpr ⟨h.1, by
    rw [hm]; exact (SplitModel.raceVal_cons_iff.mp h.2).mono fun _ h => InitConv.rc11_of_sc hrs h⟩

/-- **SC on every event, of a log with no racing read, is SC under the rule**: the conclusion of
`drf_sc_ruleAOf` with no gate read, as a log's consistency. -/
theorem cg_of_scOn (i : InitConv X V) (hW : (b.graph L).Wf)
    (hno : ∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r)
    (h : i.ScOn (fun e => ¬ (fun (_ : Eid) => False) e) (b.graph L)) :
    b.CG ((i.sc : SplitModel Md X V O).raceVal rs ok).toModel L :=
  ⟨hW, SplitModel.raceVal_cons_iff.mpr ((raceValOk_iff (InitConv.readsEvents_sc i) hW hno).mpr
    (InitConv.scOn_none_iff.mp h))⟩

variable [ScLaws Md]

/-- **DRF-SC for a set of logs under the race rule**: for a binding to RC11 under the convention
`i`, if the executions under the rule that are SC but at their gate reads, with the label
functions of the logs of `Logs`, have no race of either kind, a log of `Logs` consistent as a whole
under the rule, whose graph is in the general fragment of locks with its atomic accesses to ordered
locations ordered (`hord`, from the graph's consistency under the rule), has none, so no read of
it gets the rule's value; its ordered locations are ordered, RC11 accepts it, and it is SC on the
events that are not gate reads (with no gate read, SC under the rule accepts the log,
`cg_of_scOn`). -/
theorem drf_sc_ruleAOf (i : InitConv X V) (Logs : List (Ev E (Access X V b.AMd)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (hm : b.model = i.rc11 rs)
    (hrs : RsLock rs) (hst : RsRule rs) (hdrf : ScRuleGateFreeA (b.LogLabs Logs) gate i rs ok
      (i.rc11 rs).cons)
    (hL : Logs L) (hw : (b.raceVal rs ok).WCons L)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.rc11 rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) := by
  obtain ⟨hW, hok⟩ := raceVal_wcons.mp hw
  rw [hm] at hok
  exact drf_sc_ruleA i _ gate hrs hst hdrf ⟨L, hL, rfl⟩ hW hok hsync (hord hW hok) hsrc

/-! ### For a program's behaviours

`drf_sc_ruleAOf` at the logs of the runs judged letter-first (`RunLogT`, for the behaviours judged
letter-first, `BehavesT`) and at the logs of the runs continued arbitrarily after UB (`RunLog`, for
the whole-run behaviours, `BehavesW`). The first hypothesis is the weaker
(`ScRuleFree.of_runLabs`): it holds of the two readers, which the second rejects
(`FVM.Tests.Memory.Binding.DRF.Binding`, `twoReaders_accepted`, `twoReaders_rejected`). -/

/-- **DRF-SC for a program's behaviours judged letter-first under the race rule** (`BehavesT`),
the hypothesis over its runs judged letter-first (`RunLabsT`). -/
theorem drf_sc_ruleAT (i : InitConv X V) (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : b.model = i.rc11 rs) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabsT p pick c₀) gate i rs ok
      (i.rc11 rs).cons)
    (h : (b.raceVal rs ok).BehavesT p pick po c₀ L β)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.rc11 rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  have h' := h.runLogT
  drf_sc_ruleAOf i _ gate hm hrs hst hdrf h'.1 h'.2 hsync hord hsrc

/-- **DRF-SC for a program's whole-run behaviours under the race rule** (`BehavesW`), the
hypothesis over its runs continued arbitrarily after UB (`RunLabs`): it fails for race-free
programs where two threads read one location and use the value where poison is UB
(`twoReaders_rejected`); `drf_sc_ruleAT`'s does not. -/
theorem drf_sc_ruleAW (i : InitConv X V) (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : b.model = i.rc11 rs) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabs p pick c₀) gate i rs ok
      (i.rc11 rs).cons)
    (h : (b.raceVal rs ok).BehavesW p pick po c₀ L β)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.rc11 rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  have h' := h.runLog
  drf_sc_ruleAOf i _ gate hm hrs hst hdrf h'.1 h'.2 hsync hord hsrc

/-- **DRF-SC for the logs of a program's runs with each faulting move judged by `J`**
(`RunJ`): a run's log consistent as a whole under the rule, the hypothesis over the label
functions of the runs judged by `J` (`RunLabsJ`). -/
theorem drf_sc_ruleAJ (i : InitConv X V)
    (J : POrc → Judge (b.raceVal rs ok).TSt (b.raceVal rs ok).LMem Err E C R (Access X V (b.raceVal rs ok).AMd))
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (hm : b.model = i.rc11 rs)
    (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabsJ J p pick c₀) gate i rs ok
      (i.rc11 rs).cons)
    {A : List (Tid × Fault Err)}
    (h : RunJ (J po) ((b.raceVal rs ok).prog p pick) po ((b.raceVal rs ok).initCfg c₀) L A)
    (hw : (b.raceVal rs ok).WCons L)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.rc11 rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  drf_sc_ruleAOf i _ gate hm hrs hst hdrf ⟨po, A, h⟩ hw hsync hord hsrc

/-- **DRF-SC for the logs the safety judgement judges** (`RunJ (Judge.ubAlways keep drop)`, the runs
of `ReportsJ (Judge.ubAlways keep drop)`): each faulting move's events whole, filtered by `keep`, or
filtered by `drop` when it faults with UB whatever its oracle (`Judge.ubAlways`). `drf_sc_ruleAJ` at
that judge. Its hypothesis ranges over more runs than the letter-first one (`RunJ.mono`: a run
judged letter-first is one of them), so it is the stronger. -/
theorem drf_sc_ruleAU (i : InitConv X V) (keep drop : Ev E (Access X V b.AMd) → Bool)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (hm : b.model = i.rc11 rs)
    (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabsJ
      (fun po k j f => Judge.ubAlways keep drop ((b.raceVal rs ok).prog p pick) po k j f) p pick c₀)
      gate i rs ok
      (i.rc11 rs).cons)
    {A : List (Tid × Fault Err)}
    (h : RunJ (Judge.ubAlways keep drop ((b.raceVal rs ok).prog p pick) po) ((b.raceVal rs ok).prog p pick) po ((b.raceVal rs ok).initCfg c₀) L A)
    (hw : (b.raceVal rs ok).WCons L)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.rc11 rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  drf_sc_ruleAJ i (fun po k j f => Judge.ubAlways keep drop ((b.raceVal rs ok).prog p pick) po k j f) gate
    hm hrs hst hdrf h hw hsync hord hsrc

/-! ### Over coherence-only

The same theorems for a binding whose model accepts only graphs coherence-only accepts under the
convention (`hm`): RC11 under it (`InitConv.coh_of_rc11`), coherence-only under it, or a model
that refines either. -/

/-- **DRF-SC for a set of logs under the race rule, over coherence-only** (`drf_sc_ruleA_coh`): as
`drf_sc_ruleAOf`, for a binding whose model accepts only graphs that coherence-only accepts under
the convention `i`; coherence-only then accepts the log's graph. -/
theorem drf_sc_ruleAOf_coh (i : InitConv X V) (Logs : List (Ev E (Access X V b.AMd)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : ∀ G, b.model.cons G → (i.coh rs).cons G)
    (hrs : RsLock rs) (hst : RsRule rs) (hdrf : ScRuleGateFreeA (b.LogLabs Logs) gate i rs ok
      (i.coh rs).cons)
    (hL : Logs L) (hw : (b.raceVal rs ok).WCons L)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.coh rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.coh rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) := by
  obtain ⟨hW, hok⟩ := raceVal_wcons.mp hw
  have hok' := hok.mono hm
  exact drf_sc_ruleA_coh i _ gate hrs hst (fun _ h => h) hdrf ⟨L, hL, rfl⟩ hW hok' hsync
    (hord hW hok') hsrc

/-- **DRF-SC for a program's behaviours judged letter-first, over coherence-only**
(`drf_sc_ruleAOf_coh`). -/
theorem drf_sc_ruleAT_coh (i : InitConv X V) (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : ∀ G, b.model.cons G → (i.coh rs).cons G) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabsT p pick c₀) gate i rs ok
      (i.coh rs).cons)
    (h : (b.raceVal rs ok).BehavesT p pick po c₀ L β)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.coh rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.coh rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  have h' := h.runLogT
  drf_sc_ruleAOf_coh i _ gate hm hrs hst hdrf h'.1 h'.2 hsync hord hsrc

/-- **DRF-SC for a program's whole-run behaviours, over coherence-only**
(`drf_sc_ruleAOf_coh`). -/
theorem drf_sc_ruleAW_coh (i : InitConv X V) (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : ∀ G, b.model.cons G → (i.coh rs).cons G) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabs p pick c₀) gate i rs ok
      (i.coh rs).cons)
    (h : (b.raceVal rs ok).BehavesW p pick po c₀ L β)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.coh rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.coh rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  have h' := h.runLog
  drf_sc_ruleAOf_coh i _ gate hm hrs hst hdrf h'.1 h'.2 hsync hord hsrc

/-- **DRF-SC for the logs of a program's runs with each faulting move judged by `J`, over
coherence-only** (`drf_sc_ruleAOf_coh`). -/
theorem drf_sc_ruleAJ_coh (i : InitConv X V)
    (J : POrc → Judge (b.raceVal rs ok).TSt (b.raceVal rs ok).LMem Err E C R (Access X V (b.raceVal rs ok).AMd))
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : ∀ G, b.model.cons G → (i.coh rs).cons G) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabsJ J p pick c₀) gate i rs ok
      (i.coh rs).cons)
    {A : List (Tid × Fault Err)}
    (h : RunJ (J po) ((b.raceVal rs ok).prog p pick) po ((b.raceVal rs ok).initCfg c₀) L A)
    (hw : (b.raceVal rs ok).WCons L)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.coh rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.coh rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  drf_sc_ruleAOf_coh i _ gate hm hrs hst hdrf ⟨po, A, h⟩ hw hsync hord hsrc

/-- **DRF-SC for the logs the safety judgement judges, over coherence-only**
(`drf_sc_ruleAJ_coh` at `Judge.ubAlways`). -/
theorem drf_sc_ruleAU_coh (i : InitConv X V) (keep drop : Ev E (Access X V b.AMd) → Bool)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hm : ∀ G, b.model.cons G → (i.coh rs).cons G) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleGateFreeA ((b.raceVal rs ok).RunLabsJ
      (fun po k j f => Judge.ubAlways keep drop ((b.raceVal rs ok).prog p pick) po k j f) p pick c₀)
      gate i rs ok
      (i.coh rs).cons)
    {A : List (Tid × Fault Err)}
    (h : RunJ (Judge.ubAlways keep drop ((b.raceVal rs ok).prog p pick) po) ((b.raceVal rs ok).prog p pick) po ((b.raceVal rs ok).initCfg c₀) L A)
    (hw : (b.raceVal rs ok).WCons L)
    (hsync : (b.graph L).LockModes ord (gate (b.graph L).lab))
    (hord : (b.graph L).Wf →
      (b.graph L).RaceValOk (i.coh rs).cons ((RC11.hb rs).den (b.graph L)) ok →
        (b.graph L).OrdFreeAtomic rs ord (gate (b.graph L).lab))
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r →
      ∃ w, (b.graph L).isW w ∧ (b.graph L).sameLoc r w ∧ (RC11.hb rs).den (b.graph L) w r) :
    (b.graph L).RaceFreeA rs ∧ (b.graph L).OrdFree rs ord (gate (b.graph L).lab) ∧
      (∀ r, ¬ (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) ∧
      (i.coh rs).cons (b.graph L) ∧ i.ScOn (fun e => ¬ gate (b.graph L).lab e) (b.graph L) :=
  drf_sc_ruleAJ_coh i (fun po k j f => Judge.ubAlways keep drop ((b.raceVal rs ok).prog p pick) po k j f)
    gate hm hrs hst hdrf h hw hsync hord hsrc

end Binding

end FVM.Memory.Binding
