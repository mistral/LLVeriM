import FVM.Libraries.Memory.Binding.DRF.Rule
import FVM.Tests.Memory.Binding.DRF.Program
import FVM.Tests.Memory.Binding.RaceVal

/-!
# Tests of `DRF.Binding` and `DRF.Rule`: DRF-SC under the race rule

The fragment where every synchronising event is SC is `drf_sc_ruleA`'s case with no ordered
location and no gate read (`drf_sc_ruleSc`, below). The hypothesis asks SC of the revaluation of
the racing reads but for the causal axiom, and the axiom of the execution itself, whose racing
reads take no write (`ScRuleFree`); so the theorems below take no hypothesis on causal edges
(`toy_sc_drf`, `twoReaders_drf`). They discharge the hypothesis for their programs because every
access is SC, or because nothing is written; a program with an unordered spawn whose hypothesis
is proved is in `FVM.Tests.Memory.Binding.DRF.Cau` (`pos_hyp`). The rejections below are stated
with the hypothesis `drf_sc_ruleA` takes, through the hypothesis over SC executions it implies
(`ScRuleGateFreeA.sc`).

Races are measured with RC11's happens-before (C++11 release sequence); a racing read's label reads
`7`, which stands for poison (`Lab.ReadsVal 7`); memories start at `0` (`SC.splitInit`,
`RC11.splitInit`) or the graphs have every read sourced.

* **The `freeze` self-justification** (`sjG`): SC under the rule accepts the execution where both
  reads race, read `7` and both writes happen, and it is racy, so the hypothesis of DRF-SC under the
  rule rejects the program (`selfJust_rejected`), which the plain SC hypothesis accepts
  (`FVM.Tests.Memory.Binding.DRF.Program`, `selfJustSc`).
* **Two readers and arbitrary continuation** (`trG`): two unordered plain reads of `x`, each
  thread writing `x` after the UB its read's `7` leads to; SC under the rule accepts it and it is
  racy, so the hypothesis of DRF-SC under the rule rejects every program whose label functions
  include it (`twoReaders_rejected`), though the two reads alone are race-free
  (`twoReaders_free`): the limit of the hypotheses over `Binding.RunLabs`, which those over the
  runs judged letter-first do not have (below).
* **Store buffering with SC atomics** (`sbSc`, a straight-line program): no execution races
  (`sb_free`); DRF-SC under the rule derives that RC11 under the rule rejects the weak outcome
  (`sbW_not_rc11`) and accepts the others as SC.
* **Message passing with an SC flag and plain data read only after the flag read `1`** (`mpRuns`):
  the SC executions under the rule are race-free (`mp_free`: the flag read races with nothing, so it
  keeps its source, the flag write); DRF-SC under the rule then rejects both the data read of the
  initial value (`mpW_not_rc11`) and of the rule's `7` (`mp7_not_rc11`).
* **Two readers judged letter-first** (`twoReaders_accepted`): over the runs judged letter-first
  (`Binding.RunLabsT`) no thread writes after its UB, so the hypothesis holds of the two readers,
  races of either kind counted, and DRF-SC under the rule applies to their behaviours judged
  letter-first (`twoReaders_drf`).
* **The toy language**: with SC accesses only, DRF-SC under the rule holds of every program
  (`toy_sc_drf`, store buffering `sbProg`); with its five modes bound to RC11 (`Br`), message
  passing with a plain flag has a racy SC execution under the rule, a run of the program whose two
  reads read `7` (`mpPlain_rejected`).
* **Thread ends** (`endsLog`): two threads end after the phase they meet at, with drops that order
  only causally; the log's graph meets `Graph.NoLeave` (`ends_noLeave`, by `Binding.graph_noLeave`),
  and DRF-SC's hypothesis without the causal axiom follows from the one over SC executions on its
  labels (`ends_scOnO`, by `ScRuleFreeA.scOnO_of_sc_noLeave`).
* **Thread ends after a barrier that orders a write before a read** (`mbLog`): the same ends, with
  a plain write before thread `0`'s arrival and a plain read after thread `1`'s leave; the barrier
  orders them (`mb_po`), so no graph with the log's labels races (`mb_free`), and
  `ScRuleFreeA.scOnO_of_sc_noLeave` applies with that race freedom (`mb_scOnO`). These two show the
  theorem applies; race freedom there holds of every graph with the labels.
* **Thread ends after release/acquire message passing** (`mpeG`): the graph whose acquire read has
  no source races (`mpeG_racyA`), but every SC execution with these labels is race-free through
  reads-from (`mpe_sc_free`), and `ScRuleFreeA.scOnO_of_sc_noLeave`, with `Graph.NoLeave` for the
  drops (`mpe_noLeave`), carries that to the executions SC accepts but for the causal axiom
  (`mpe_scOnO`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check scSync_of_check scModes_of_check)

namespace FVM.Tests.Memory.Binding.DRF.Rule

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF
open _root_.FVM.Memory.Binding.RaceVal (racyOk_of_check racyReadB hbRows hbOk setLab revalAt_setLab racyRead_of_check)

/-! ## Release sequences -/

example : RsRule (RC11.rs11 : RE Mo Nat Nat Empty) := rs11_rule
example : RsRule (RC11.rs20 : RE Mo Nat Nat Empty) := rs20_rule

/-! ## Support -/

/-- **DRF-SC under the rule in the fragment where every synchronising event is SC**: `drf_sc_ruleA`
with no ordered location and no gate read, the hypothesis over executions SC but for the causal
axiom, which the execution keeps (`ScRuleFreeA.gateFree`), and SC on every event
(`InitConv.scOn_none_iff`). -/
theorem drf_sc_ruleSc {Md X V O : Type} [ModeClass Md] [ScLaws Md] [DecidableEq X]
    (i : InitConv X V) {rs : RE Md X V O} {ok : Lab Md X V O → Prop}
    (P : (Eid → Option (Lab Md X V O)) → Prop) (hrs : RsLock rs) (hst : RsRule rs)
    (hdrf : ScRuleFreeA P (i.ScOnO fun _ => True) rs ok) {G : Graph Md X V O}
    (hP : P G.lab) (hG : G.Wf) (hsync : G.ScModes)
    (hc : G.RaceValOk (i.rc11 rs).cons ((RC11.hb rs).den G) ok)
    (hsrc : i.srcOf = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    G.RaceFreeA rs ∧ (∀ r, ¬ G.RacyRead ((RC11.hb rs).den G) r) ∧ (i.rc11 rs).cons G ∧
      (i.sc : SplitModel Md X V O).cons G :=
  have h := drf_sc_ruleA (ord := fun _ => false) i P (fun _ _ => False) hrs hst hdrf.gateFree hP hG
    hc hsync.lockModes (ordFree_none rs).atomic hsrc
  ⟨h.1, h.2.2.1, h.2.2.2.1, InitConv.scOn_none_iff.mp h.2.2.2.2⟩

/-- A value change twice is the second one. -/
theorem setRval_setRval {Md X V O : Type} (l : Lab Md X V O) (v w : V) :
    (l.setRval v).setRval w = l.setRval w := by
  cases l <;> rfl

/-- Revaluations compose. -/
theorem RevalAt.trans {Md X V O : Type} {S : Eid → Prop} {G G₁ G₂ : Graph Md X V O}
    (h₁ : G.RevalAt S G₁) (h₂ : G₁.RevalAt S G₂) :
    G.RevalAt S G₂ := by
  refine ⟨h₂.1.trans h₁.1, fun e he => (h₂.2.1 e he).trans (h₁.2.1 e he), fun e => ?_⟩
  rcases h₂.2.2 e with h | ⟨hs, w, h⟩
  · rw [h]; exact h₁.2.2 e
  · rcases h₁.2.2 e with h' | ⟨-, v, h'⟩
    · exact .inr ⟨hs, w, by rw [h, h']⟩
    · refine .inr ⟨hs, w, ?_⟩
      rw [h, h']
      cases G.lab e <;> simp [setRval_setRval]

/-- **A graph none of whose accesses races is race-free**: every access is atomic. -/
theorem raceFree_of_atomic {G : FVM.Tests.Concurrency.Model.Gr} (rs : RE Mo Nat Nat Empty)
    (h : ∀ e l, G.lab e = some l → l.loc?.isSome → l.md ModeClass.atomic = true) :
    G.RaceFree rs := by
  rintro ⟨a, b, -, ⟨x, ha, hb⟩, -, hat, -, -⟩
  have hacc : ∀ e, G.loc? e = some x → G.IsAtomic e := fun e he => by
    unfold Graph.loc? at he
    cases hl : G.lab e with
    | none => rw [hl] at he; cases he
    | some l =>
      rw [hl] at he
      exact ⟨l, hl, h e l hl (by simp [show l.loc? = some x from he])⟩
  exact hat ⟨hacc a ha, hacc b hb⟩

/-- RC11's race check with the C++11 release sequence on a graph from lists. -/
abbrev hb11Ok (thr : Thr) (rfL coL : List (Eid × Eid)) : Bool := hbOk thr rfL coL RC11.rs11

/-! ## The `freeze` self-justification under the race rule

`r1 = x; if (freeze r1 == 1) y := 1 ‖ r2 = y; if (freeze r2 == 1) x := 1`, plain accesses, over
memories that start at `0`: both reads race with the other thread's write, so under the rule they
read `7` (standing for poison), `freeze` gives `1`, and both writes happen. SC under the rule
accepts this execution (its revaluation reads the initial values), and it is racy: **the
hypothesis of DRF-SC under the rule rejects the program** (`selfJust_rejected`), where the plain
SC hypothesis accepts it (`FVM.Tests.Memory.Binding.DRF.Program`, `selfJustSc`). -/

/-- both reads read `7` with no source, both writes happen -/
def sjThr : Thr := [[.rd .na 0 7, .wr .na 1 1], [.rd .na 1 7, .wr .na 0 1]]
/-- the self-justified execution under the rule -/
abbrev sjG : FVM.Tests.Concurrency.Model.Gr := mkG sjThr [] []
/-- its revaluation: both reads read the initial value -/
abbrev sjR : FVM.Tests.Concurrency.Model.Gr := mkG (setLab (setLab sjThr ⟨0, 0⟩ (.rd .na 0 0)) ⟨1, 0⟩ (.rd .na 1 0)) [] []

theorem sj_racy : ¬ sjG.RaceFree RC11.rs11 := racy_of_check (by decide +kernel) (by decide +kernel)

/-- **SC under the race rule, over memories that start at `0`, accepts the self-justified
execution.** -/
theorem sj_sc : sjG.RaceValOk (SC.splitInit (fun _ => 0) : SplitModel Mo Nat Nat Empty).cons
    ((RC11.hb RC11.rs11).den sjG) (Lab.ReadsVal 7) := by
  have hw : wfB sjThr [] [] = true := by decide +kernel
  have hok : hb11Ok sjThr [] [] = true := by decide +kernel
  refine ⟨racyOk_of_check (fun l => decide_eq_true_iff) hw hok (by decide +kernel), sjR,
    wfB_iff.mp (by decide +kernel), ?_, ⟨⟨cons_of_check (by decide +kernel) (by decide +kernel),
      initVal_of_initB (by decide +kernel)⟩, trivial⟩⟩
  have h1 := racyRead_of_check (e := ⟨0, 0⟩) hw hok (by decide +kernel)
  have h2 := racyRead_of_check (e := ⟨1, 0⟩) hw hok (by decide +kernel)
  exact RevalAt.trans (revalAt_setLab (lr := (.rd .na 0 7 : L)) (by decide +kernel) h1 0)
    (revalAt_setLab (lr := (.rd .na 1 7 : L)) (by decide +kernel) h2 0)

/-- **The hypothesis of DRF-SC under the rule rejects the self-justifying program**: any program
with the labels of that execution has a racy SC execution under the rule. -/
theorem selfJust_rejected (P : (Eid → Option L) → Prop) (hP : P sjG.lab) :
    ¬ ScRuleGateFreeA P (fun _ _ => False) (.init fun _ => 0) RC11.rs11 (Lab.ReadsVal 7)
      ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons :=
  fun h => sj_racy (h.sc rs11_ok sjG hP (wfB_iff.mp (by decide +kernel)) sj_sc
    (Cat.causalAx_holds_of (not_cau_of_check (by decide +kernel)))).raceFree

/-- RC11 under the rule accepts it too: it is a behaviour of the program under the rule. -/
example : sjG.RaceValOk (RC11.splitInit (fun _ => 0) RC11.rs11 : SplitModel Mo Nat Nat Empty).cons
    ((RC11.hb RC11.rs11).den sjG) (Lab.ReadsVal 7) :=
  sj_sc.mono fun _ h => ⟨⟨rc11_of_sc rs11_ok.back h.1.1, h.1.2⟩, trivial⟩

/-! ## Two readers and arbitrary continuation: the limit of the hypothesis

Two threads each read `x` plainly, unordered by happens-before, and use the value where poison is UB
(a branch, say). Race-free by the language reference, with no UB. But the label functions of a
binding's runs (`Binding.RunLabs`) include runs that go on arbitrarily after UB: one where each read
gets the rule's `7`, each thread has UB, and each then writes `x`. Each read now races with the
other thread's write after UB, SC under the rule accepts that execution, and it is racy: **the
hypothesis of DRF-SC under the rule rejects every program whose label functions include it**
(`twoReaders_rejected`), so the binding theorem over `RunLabs` (`Binding.drf_sc_ruleAW`) says
nothing of such a common race-free pattern. The same two reads without the writes after UB race with
nothing (`twoReaders_free`). -/

/-- each thread reads `x`, gets `7`, and writes `x` after its UB -/
def trThr : Thr := [[.rd .na 0 7, .wr .na 0 5], [.rd .na 0 7, .wr .na 0 6]]
/-- the writes' coherence order -/
def trCo : List (Eid × Eid) := [(⟨0, 1⟩, ⟨1, 1⟩)]
/-- the execution with the writes after UB -/
abbrev trG : FVM.Tests.Concurrency.Model.Gr := mkG trThr [] trCo
/-- its revaluation: both reads read the initial value -/
abbrev trR : FVM.Tests.Concurrency.Model.Gr :=
  mkG (setLab (setLab trThr ⟨0, 0⟩ (.rd .na 0 0)) ⟨1, 0⟩ (.rd .na 0 0)) [] trCo

theorem tr_racy : ¬ trG.RaceFree RC11.rs11 := racy_of_check (by decide +kernel) (by decide +kernel)

/-- **SC under the race rule, over memories that start at `0`, accepts the two readers' execution
with the writes after UB.** -/
theorem tr_sc : trG.RaceValOk (SC.splitInit (fun _ => 0) : SplitModel Mo Nat Nat Empty).cons
    ((RC11.hb RC11.rs11).den trG) (Lab.ReadsVal 7) := by
  have hw : wfB trThr [] trCo = true := by decide +kernel
  have hok : hb11Ok trThr [] trCo = true := by decide +kernel
  refine ⟨racyOk_of_check (fun l => decide_eq_true_iff) hw hok (by decide +kernel), trR,
    wfB_iff.mp (by decide +kernel), ?_, ⟨⟨cons_of_check (by decide +kernel) (by decide +kernel),
      initVal_of_initB (by decide +kernel)⟩, trivial⟩⟩
  have h1 := racyRead_of_check (e := ⟨0, 0⟩) hw hok (by decide +kernel)
  have h2 := racyRead_of_check (e := ⟨1, 0⟩) hw hok (by decide +kernel)
  exact RevalAt.trans (revalAt_setLab (lr := (.rd .na 0 7 : L)) (by decide +kernel) h1 0)
    (revalAt_setLab (lr := (.rd .na 0 7 : L)) (by decide +kernel) h2 0)

/-- **The hypothesis of DRF-SC under the rule rejects every program whose label functions include
the two readers' execution with writes after UB**, though the two reads alone are race-free. -/
theorem twoReaders_rejected (P : (Eid → Option L) → Prop) (hP : P trG.lab) :
    ¬ ScRuleGateFreeA P (fun _ _ => False) (.init fun _ => 0) RC11.rs11 (Lab.ReadsVal 7)
      ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons :=
  fun h => tr_racy (h.sc rs11_ok trG hP (wfB_iff.mp (by decide +kernel)) tr_sc
    (Cat.causalAx_holds_of (not_cau_of_check (by decide +kernel)))).raceFree

/-- The two reads with no write after UB (the language reference's reading: both read `0`) race with
nothing. -/
theorem twoReaders_free :
    (mkG [[.rd .na 0 0], [.rd .na 0 0]] [] [] : FVM.Tests.Concurrency.Model.Gr).RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-! ## Store buffering with SC atomics

Every access of the program is SC, so no execution of it races, under any model (`sb_free`).
DRF-SC under the rule then decides RC11 under the rule on it: the weak outcome, both reads of the
initial value, is not an execution under the rule, because SC rejects it (`sbW_not_rc11`). -/

/-- store buffering, every access SC -/
def sbSc : List (List Ins) := [[.wr .sc 0 1, .rd .sc 1], [.wr .sc 1 1, .rd .sc 0]]

theorem sbSc_md {e : Eid} {i : Ins} (h : insAt sbSc e = some i) : i.md = .sc := by
  obtain ⟨t, k⟩ := e
  rcases t with _ | _ | t <;> rcases k with _ | _ | k <;> simp [insAt, sbSc] at h <;> subst h <;>
    rfl

/-- **The SC executions of store buffering with SC atomics are race-free under the rule**: no
execution of it has a plain access. -/
theorem sb_free (cons : FVM.Tests.Concurrency.Model.Gr → Prop) (ok : L → Prop) :
    ScRuleFree (slProg sbSc).runs cons RC11.rs11 ok := by
  intro H hP _ _ _
  refine raceFree_of_atomic _ fun e l hl _ => ?_
  have h := hP e l hl
  cases hi : insAt sbSc e with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    rw [(Ins.gives_loc h).2, sbSc_md hi]; rfl

/-- the weak outcome: both reads see the initial value (no source) -/
def sbWThr' : Thr := [[.wr .sc 0 1, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 0]]
/-- its graph -/
abbrev sbW' : FVM.Tests.Concurrency.Model.Gr := mkG sbWThr' [] []

/-- **DRF-SC under the rule decides RC11 under the rule on the weak outcome**: SC rejects it, so
RC11 under the rule does. -/
theorem sbW_not_rc11 (ok : L → Prop) :
    ¬ sbW'.RaceValOk (rc11.cons .anyValue) ((RC11.hb RC11.rs11).den sbW') ok := fun hc =>
  (not_cons_of_checkPair (c := sc) (src := .anyValue) (by decide +kernel) (by decide +kernel))
    (drf_sc_ruleSc (.src .anyValue) _ rs11_lock rs11_rule (sb_free _ ok).noApart
      ⟨runs_of_check (by decide +kernel), (scSync_of_check (by decide +kernel)).nap⟩
      (wfB_iff.mp (by decide +kernel)) (scSync_of_check (by decide +kernel)).scModes
      (hc.mono fun _ h => ⟨h, trivial⟩) (.inl rfl)).2.2.2.1

/-- an outcome both models accept: thread `1` reads `x = 1` -/
def sbOkThr' : Thr := [[.wr .sc 0 1, .rd .sc 1 0], [.wr .sc 1 1, .rd .sc 0 1]]
/-- its graph -/
abbrev sbOk' : FVM.Tests.Concurrency.Model.Gr := mkG sbOkThr' [(⟨1, 1⟩, ⟨0, 0⟩)] []

/-- **DRF-SC under the rule on an execution RC11 accepts under it**: race-free, no read gets the
rule's value, and SC accepts it. -/
example (ok : L → Prop) : sbOk'.RaceFree RC11.rs11 ∧ sc.cons .anyValue sbOk' := by
  have hc : sbOk'.RaceValOk (rc11.cons .anyValue) ((RC11.hb RC11.rs11).den sbOk') ok :=
    (raceValOk_iff (Cat.readsEvents _ _) (wfB_iff.mp (by decide +kernel))
      ((raceFree_of_check (by decide +kernel) (by decide +kernel)).not_racyRead_of
        (Graph.apartFree_of (fun _ _ => rfl) _))).mpr
      (cons_of_check (by decide +kernel) (by decide +kernel))
  have := drf_sc_ruleSc (.src .anyValue) _ rs11_lock rs11_rule (sb_free _ ok).noApart
    ⟨runs_of_check (by decide +kernel), (scSync_of_check (by decide +kernel)).nap⟩
    (wfB_iff.mp (by decide +kernel)) (scSync_of_check (by decide +kernel)).scModes
    (hc.mono fun _ h => ⟨h, trivial⟩) (.inl rfl)
  exact ⟨this.1.raceFree, this.2.2.2.1⟩

/-! ## Races of either kind under the rule: a mixed-size program

`sbMixCode` (`FVM.Tests.Memory.Binding.DRF.Program`): store buffering at width `4`, thread `0`
reading `x` back at width `2`. Its executions are outside the narrow fragment (`ScSync`), so a
hypothesis over data races only does not reach them; none of them has a race of either kind
(`sbMix_freeA`), so `drf_sc_ruleA` applies (`drf_sc_ruleSc`), with no apart-freedom of the
execution assumed: the weak outcome is not an execution under the rule, because SC rejects it
(`sbMixW_not_rule`). -/

/-- **The SC executions of the mixed-size program under the rule have no race of either kind.** -/
theorem sbMix_ruleFree (cons : Graph WMo Nat Nat Empty → Prop) (ok : WL → Prop) :
    ScRuleFreeA (slProgW sbMixCode).runs cons RC11.rs11 ok :=
  fun H hP _ _ _ => sbMix_freeA H hP

/-- **DRF-SC under the rule with races of either kind decides RC11 under the rule on the weak
outcome**: SC rejects it, so RC11 under the rule does. -/
theorem sbMixW_not_rule (ok : WL → Prop) :
    ¬ sbMixWG.RaceValOk ((RC11.cat11 : Cat WMo Nat Nat Empty).cons .anyValue)
      ((RC11.hb RC11.rs11).den sbMixWG) ok := fun hc =>
  (not_cons_of_checkPair (c := SC.cat) (src := .anyValue) (by decide +kernel) (by decide +kernel))
    (drf_sc_ruleSc (.src .anyValue) _ rs11_lock rs11_rule (sbMix_ruleFree _ ok)
      (runsW_of_check (by decide +kernel)) (wfB_iff.mp (by decide +kernel))
      (scModes_of_check (by decide +kernel)) (hc.mono fun _ h => ⟨h, trivial⟩)
      (.inl rfl)).2.2.2.1

/-! ## Message passing with an SC flag and plain data

Thread `0` writes the data `x := 1` plainly, then the flag `y := 1` (SC); thread `1` reads the
flag (SC) and reads the data plainly only if the flag read `1`; memories start at `0`. Its SC
executions under the rule are race-free (`mp_free`): the flag read races with nothing (every flag
access is SC), so it keeps its source, which has to be the flag write (the initial value is `0`),
and that synchronises. DRF-SC under the rule then says that the data read reads `1`: it reads
neither the initial value (`mpW_not_rc11`) nor the rule's `7` (`mp7_not_rc11`). -/

/-- **The label functions of message passing's runs.** -/
def mpRuns (L : Eid → Option L) : Prop :=
  ∀ e l, L e = some l →
    (e = ⟨0, 0⟩ ∧ l = .wr .na 0 1) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .sc 1 1) ∨
    (e = ⟨1, 0⟩ ∧ ∃ v, l = .rd .sc 1 v) ∨
    (e = ⟨1, 1⟩ ∧ (∃ u, l = .rd .na 0 u) ∧ L ⟨1, 0⟩ = some (.rd .sc 1 1))

/-- **The SC executions of message passing under the rule are race-free.** -/
theorem mp_free (ok : L → Prop) :
    ScRuleFree mpRuns ((InitConv.init fun _ => 0).ScOnO fun _ => True) RC11.rs11 ok := by
  rintro H hP hW hok - ⟨a, b, hne, ⟨x, hxa, hxb⟩, -, hat, hab, hba⟩
  -- the accesses: the data write, a flag access (SC), or the data read after a flag read of `1`
  have hcase : ∀ e x, H.loc? e = some x → (e = ⟨0, 0⟩ ∧ x = 0 ∧ H.lab e = some (.wr .na 0 1)) ∨
      (x = 1 ∧ H.IsAtomic e) ∨ (e = ⟨1, 1⟩ ∧ x = 0 ∧ H.lab ⟨1, 0⟩ = some (.rd .sc 1 1)) := by
    intro e x he
    unfold Graph.loc? at he
    cases hl : H.lab e with
    | none => rw [hl] at he; cases he
    | some l =>
      rw [hl] at he
      rcases hP e l hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨rfl, ⟨u, rfl⟩, h1⟩
      · exact .inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩
      · exact .inr (.inl ⟨by simpa [Lab.loc?] using he.symm, _, hl, rfl⟩)
      · exact .inr (.inl ⟨by simpa [Lab.loc?] using he.symm, _, hl, rfl⟩)
      · exact .inr (.inr ⟨rfl, by simpa [Lab.loc?] using he.symm, h1⟩)
  -- the flag read races with nothing: every flag access is SC
  have hnr : H.lab ⟨1, 0⟩ = some (.rd .sc 1 1) →
      ¬ H.RacyRead ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ := by
    rintro hr1 ⟨-, a', b', ha', hb', hr⟩
    obtain ⟨-, -, -, hat', -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) _ a' b')
    have hy : H.loc? ⟨1, 0⟩ = some 1 := by simp [Graph.loc?, hr1, Lab.loc?]
    have hloc : ∀ c, (c = ⟨1, 0⟩ ∨ H.MaySee ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ c) →
        H.loc? c = some 1 := by
      rintro c (rfl | ⟨-, ⟨z, h1, h2⟩, -⟩)
      · exact hy
      · rw [hy] at h1; cases h1; exact h2
    have hat1 : ∀ c, H.loc? c = some 1 → H.IsAtomic c := fun c hc => by
      rcases hcase c 1 hc with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
      · cases h
      · exact h
      · cases h
    exact hat' ⟨hat1 a' (hloc a' ha'), hat1 b' (hloc b' hb')⟩
  -- so it keeps its source, the flag write, which synchronises with it
  have hmp : H.lab ⟨1, 0⟩ = some (.rd .sc 1 1) → H.mem ⟨1, 1⟩ →
      (RC11.hb RC11.rs11).den H ⟨0, 0⟩ ⟨1, 1⟩ := by
    intro hr1 hm11
    obtain ⟨-, G'', -, ⟨-, hrf, hlab⟩, hc⟩ := hok
    have hn := hnr hr1
    have hl'' : G''.lab ⟨1, 0⟩ = some (.rd .sc 1 1) := by
      rw [(hlab _).resolve_right fun ⟨hs, _⟩ => hn hs, hr1]
    cases hsrc : H.rf ⟨1, 0⟩ with
    | none =>
      have := hc.2 ⟨1, 0⟩ 1 1 (by rw [hrf _ hn, hsrc]) (by simp [Graph.loc?, hl'', Lab.loc?])
        (by simp [hl'', Lab.rval?])
      cases this
    | some w =>
      obtain ⟨-, ⟨lw, hlw, hW'⟩, z, hz1, hz2⟩ := hW.rf_dom _ _ hsrc
      rcases hP w lw hlw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨rfl, ⟨u, rfl⟩, -⟩
      · simp [Graph.loc?, hr1, hlw, Lab.loc?] at hz1 hz2 <;> omega
      · exact RC11.hb_of_mp (w := ⟨0, 1⟩) (r := ⟨1, 0⟩) (sb_po ⟨rfl, by decide, mem_of_lab hlw⟩)
          (RC11.sw_of_rf (RC11.rs11_refl hlw rfl) hlw rfl hr1 rfl rfl hsrc rfl)
          (sb_po ⟨rfl, by decide, hm11⟩)
      · cases hW'
      · cases hW'
  -- the only race could be between the data write and the data read
  rcases hcase a x hxa with ⟨ha1, hx1, -⟩ | ⟨hx1, ha1⟩ | ⟨ha1, hx1, hr1⟩ <;>
    rcases hcase b x hxb with ⟨hb1, hx2, -⟩ | ⟨hx2, hb1⟩ | ⟨hb1, hx2, hr2⟩
  · exact hne (ha1.trans hb1.symm)
  · omega
  · subst ha1 hb1; exact hab (hmp hr2 (mem_of_loc? hxb))
  · omega
  · exact hat ⟨ha1, hb1⟩
  · omega
  · subst ha1 hb1; exact hba (hmp hr1 (mem_of_loc? hxa))
  · omega
  · exact hne (ha1.trans hb1.symm)

/-- the weak outcome: the flag read reads `1` from the flag write, the data read the initial
value -/
def mpWThr : Thr := [[.wr .na 0 1, .wr .sc 1 1], [.rd .sc 1 1, .rd .na 0 0]]
/-- its graph -/
abbrev mpW : FVM.Tests.Concurrency.Model.Gr := mkG mpWThr [(⟨1, 0⟩, ⟨0, 1⟩)] []
/-- the data read reads the rule's `7` -/
def mp7Thr : Thr := [[.wr .na 0 1, .wr .sc 1 1], [.rd .sc 1 1, .rd .na 0 7]]
/-- its graph -/
abbrev mp7 : FVM.Tests.Concurrency.Model.Gr := mkG mp7Thr [(⟨1, 0⟩, ⟨0, 1⟩)] []

theorem mpRuns_of {thr : Thr} {rfL coL : List (Eid × Eid)} (u : Nat)
    (h : thr = [[.wr .na 0 1, .wr .sc 1 1], [.rd .sc 1 1, .rd .na 0 u]]) :
    mpRuns (mkG thr rfL coL).lab := by
  subst h
  rintro ⟨t, k⟩ l hl
  rcases t with _ | _ | t <;> rcases k with _ | _ | k <;> simp [Graph.lab, mkG] at hl <;> subst hl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, 1, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, ⟨u, rfl⟩, rfl⟩))

/-- **The data read does not read the initial value** under RC11 with the rule: DRF-SC under the
rule, since SC rejects it. -/
theorem mpW_not_rc11 (ok : L → Prop) :
    ¬ mpW.RaceValOk (RC11.splitInit (fun _ => 0) RC11.rs11 : SplitModel Mo Nat Nat Empty).cons
      ((RC11.hb RC11.rs11).den mpW) ok := fun hc =>
  (not_cons_of_checkPair (c := sc) (src := .anyValue) (by decide +kernel) (by decide +kernel))
    (drf_sc_ruleSc (.init fun _ => 0) _ rs11_lock rs11_rule (mp_free ok).noApart
      ⟨mpRuns_of 0 rfl, (scSync_of_check (by decide +kernel)).nap⟩
      (wfB_iff.mp (by decide +kernel)) (scSync_of_check (by decide +kernel)).scModes hc
      (.inl rfl)).2.2.2.1.1

/-- **Nor the rule's `7`**: the data read does not race, so its value is the model's, and a
sourceless read reads the initial value. -/
theorem mp7_not_rc11 :
    ¬ mp7.RaceValOk (RC11.splitInit (fun _ => 0) RC11.rs11 : SplitModel Mo Nat Nat Empty).cons
      ((RC11.hb RC11.rs11).den mp7) (Lab.ReadsVal 7) := fun hc => by
  have := (drf_sc_ruleSc (.init fun _ => 0) _ rs11_lock rs11_rule (mp_free _).noApart
    ⟨mpRuns_of 7 rfl, (scSync_of_check (by decide +kernel)).nap⟩
    (wfB_iff.mp (by decide +kernel)) (scSync_of_check (by decide +kernel)).scModes hc
    (.inl rfl)).2.2.2.1.2
  have h7 := this ⟨1, 1⟩ 0 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact absurd h7 (by decide)

/-! ## The toy language under the race rule

**With SC accesses only** (`ScMode`), every execution of every program is race-free and in the
fragment, so the hypothesis holds of every program, and DRF-SC under the rule says that every
behaviour of a toy program under RC11 with the rule is race-free and accepted by SC with the rule
(`toy_sc_drf`), store buffering (`sbProg`) among them.

**A racy program the hypothesis rejects**, on the toy with its five modes bound to RC11
(`FVM.Tests.Memory.Binding.RaceVal`'s `Br`): message passing with a plain flag and plain data
(`mpp .plain .plain`). A run reads `7` for both, with no source; SC under the rule accepts its
graph, which is racy (`mpPlain_rejected`). -/

open FVM.Tests.Memory.Binding.ToyLang (Req binding)

/-- a mode type with one mode, sequentially consistent -/
inductive ScMode where
  /-- sequentially consistent -/
  | sc
  deriving DecidableEq

instance : ModeClass ScMode where
  atomic _ := true
  rel _ := true
  acq _ := true
  sc _ := true

instance : ScLaws ScMode := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- the toy bound to RC11 (C++11 release sequence) over registers that start at `0`, every
access SC -/
abbrev bSc : Binding (Req ScMode) Empty Empty ScMode Nat Nat Empty :=
  binding (RC11.splitInit (fun _ => 0) RC11.rs11)
    (RaceRule.c11 RC11.rs11 .model fun _ _ => some .ub)

/-- Every graph over SC accesses only is race-free. -/
theorem sc_raceFree (H : Graph ScMode Nat Nat Empty) (rs : RE ScMode Nat Nat Empty) :
    H.RaceFree rs := by
  rintro ⟨a, b, -, ⟨x, ha, hb⟩, -, hat, -, -⟩
  have hacc : ∀ e, H.loc? e = some x → H.IsAtomic e := fun e he => by
    unfold Graph.loc? at he
    cases hl : H.lab e with
    | none => rw [hl] at he; cases he
    | some l =>
      rw [hl] at he
      refine ⟨l, hl, ?_⟩
      cases l <;> first | rfl | cases he
  exact hat ⟨hacc a ha, hacc b hb⟩

/-- Every graph over SC accesses only is in the fragment. -/
theorem sc_sync (H : Graph ScMode Nat Nat Empty) : H.ScSync where
  sc _ l _ h := by cases l <;> first | rfl | cases h
  nap := noApartAtomics_of fun _ _ => rfl

/-- **DRF-SC under the rule on the toy with SC accesses only**: every behaviour of every program
under RC11 with the rule is race-free, and SC with the rule accepts its log. -/
theorem toy_sc_drf {C R : Type} (p : RProg (Req ScMode) C R)
    (pick : {β : Type} → (q : Req ScMode β) → Nat → bSc.D.Ch q) (po : POrc) (c₀ : C)
    (L : List (Ev Empty (Access Nat Nat bSc.AMd))) (β : Behaviour Empty)
    (h : (bSc.raceVal RC11.rs11 (Lab.ReadsVal 7)).BehavesW p pick po c₀ L β) :
    (bSc.graph L).RaceFree RC11.rs11 ∧
      bSc.CG ((SC.splitInit (fun _ => 0) : SplitModel ScMode Nat Nat Empty).raceVal RC11.rs11
        (Lab.ReadsVal 7)).toModel L :=
  have hW := (Binding.raceVal_wcons.mp h.runLog.2).1
  have h' := Binding.drf_sc_ruleAW (.init fun _ => 0) (fun _ _ => False) rfl rs11_lock rs11_rule
    (ScRuleFreeA.gateFree fun H _ _ _ _ =>
      (sc_raceFree H _).raceFreeA (noApartAtomics_of fun _ _ => rfl)) h
    (sc_sync _).scModes.lockModes (fun _ _ => (ordFree_none _).atomic) (.inl rfl)
  ⟨h'.1.raceFree, Binding.cg_of_scOn (.init fun _ => 0) hW h'.2.2.1 h'.2.2.2.2⟩

/-- the states of store buffering: the main thread spawns `[0]`, writes `x := 1`, reads `y`;
`[0]` writes `y := 1`, reads `x` -/
inductive SbCtl where
  /-- the main thread, before the spawn -/
  | m0
  /-- the main thread, before its write -/
  | m1
  /-- the main thread, before its read -/
  | m2
  /-- the main thread, done, having read `a` -/
  | mfin (a : Nat)
  /-- `[0]`, before its write -/
  | c0
  /-- `[0]`, before its read -/
  | c1
  /-- `[0]`, done, having read `b` -/
  | cfin (b : Nat)

/-- **Store buffering on the toy**, every access SC. -/
def sbProg : RProg (Req ScMode) SbCtl Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .req (.write .sc 0 1) fun _ => .m2
    | .m2 => .req (.read .sc 1) fun a => .mfin a
    | .mfin a => .done a
    | .c0 => .req (.write .sc 1 1) fun _ => .c1
    | .c1 => .req (.read .sc 0) fun b => .cfin b
    | .cfin b => .done b

/-- Its behaviours under RC11 with the rule are race-free and SC's. -/
example (pick : {β : Type} → (q : Req ScMode β) → Nat → bSc.D.Ch q) (po : POrc)
    (L : List (Ev Empty (Access Nat Nat bSc.AMd))) (β : Behaviour Empty)
    (h : (bSc.raceVal RC11.rs11 (Lab.ReadsVal 7)).BehavesW sbProg pick po .m0 L β) :
    (bSc.graph L).RaceFree RC11.rs11 :=
  (toy_sc_drf sbProg pick po .m0 L β h).1

open FVM.Tests.Memory.Binding.ToyRC11 (Mode mpPick Lg)
open FVM.Tests.Memory.Binding (reach_of_okLog okLog)
open FVM.Tests.Memory.Binding.RaceVal (Br mpp thrOf rfOfL coOfL graph_listsR)

/-- both of the main thread's reads read `7` (choice `70`: no source) -/
def mpp77Orc : POrc :=
  ⟨fun i => ⟨fun n => if i = .root then [70, 70].getD n 0 else [1, 1].getD n 0, fun _ => 0⟩,
    fun n => [0, 1, 1, 1].getD n 0⟩

/-- the log of that run of message passing with a plain flag -/
def logPP : ToyRC11.Lg :=
  [([], .spawn [0]), ([0], .mem (.write 0 1 (.plain, some 1))),
    ([0], .mem (.write 1 1 (.plain, some 1))), ([], .mem (.read 1 7 (.plain, none))),
    ([], .mem (.read 0 7 (.plain, none)))]

theorem run_pp : okLog (runN (Br.prog (mpp .plain .plain) mpPick) mpp77Orc 10
    (0, Br.initCfg .m0)) = some logPP := by
  decide +kernel

/-- **SC with the rule accepts the run where both reads read `7`.** -/
theorem pp_sc :
    (Br.graph logPP).RaceValOk (SC.splitInit (fun _ => 0) : SplitModel ToyRC11.Mode Nat Nat Empty).cons
      ((RC11.hb RC11.rs11).den (Br.graph logPP)) (Lab.ReadsVal 7) := by
  rw [graph_listsR]
  have hw : wfB (thrOf logPP) (rfOfL logPP) (coOfL logPP) = true := by decide +kernel
  have hok : hbOk (thrOf logPP) (rfOfL logPP) (coOfL logPP) RC11.rs11 = true := by decide +kernel
  refine ⟨racyOk_of_check (fun l => decide_eq_true_iff) hw hok (by decide +kernel),
    mkG (setLab (setLab (thrOf logPP) ⟨0, 1⟩ (.rd .plain 1 0)) ⟨0, 2⟩ (.rd .plain 0 0))
      (rfOfL logPP) (coOfL logPP), wfB_iff.mp (by decide +kernel), ?_,
    ⟨⟨cons_of_check (by decide +kernel) (by decide +kernel),
      initVal_of_initB (by decide +kernel)⟩, trivial⟩⟩
  exact RevalAt.trans
    (revalAt_setLab (lr := (.rd .plain 1 7 : Lab ToyRC11.Mode Nat Nat Empty)) (by decide +kernel)
      (racyRead_of_check (e := ⟨0, 1⟩) hw hok (by decide +kernel)) 0)
    (revalAt_setLab (lr := (.rd .plain 0 7 : Lab ToyRC11.Mode Nat Nat Empty)) (by decide +kernel)
      (racyRead_of_check (e := ⟨0, 2⟩) hw hok (by decide +kernel)) 0)

/-- **The hypothesis rejects message passing with a plain flag**: an SC execution of it under the
rule races. -/
theorem mpPlain_rejected :
    ¬ ScRuleGateFreeA (Br.RunLabs (mpp .plain .plain) mpPick .m0) (fun _ _ => False)
      (.init fun _ => 0) RC11.rs11 (Lab.ReadsVal 7)
      ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons := fun h => by
  have hW : (Br.graph logPP).Wf := by rw [graph_listsR]; exact wfB_iff.mp (by decide +kernel)
  have hr : ¬ (Br.graph logPP).RaceFree RC11.rs11 := by
    rw [graph_listsR]; exact racy_of_check (by decide +kernel) (by decide +kernel)
  have hca : (Cat.causalAx : Ax ToyRC11.Mode Nat Nat Empty).holds (Br.graph logPP) := by
    rw [graph_listsR]; exact Cat.causalAx_holds_of (not_cau_of_check (by decide +kernel))
  exact hr (h.sc rs11_ok _ ⟨logPP, ⟨mpp77Orc, .inl (reach_of_okLog run_pp)⟩, rfl⟩ hW pp_sc
    hca).raceFree

/-! ## Two readers judged letter-first: the hypothesis holds

Over the runs judged letter-first (`Binding.RunLabsT`) a thread makes no move after its UB, so no
run of the two readers (`FVM.Tests.Memory.Binding.RaceVal`, `twoR`) logs a write: each
thread only reads `x` (`trInv_reachS`). Every graph with the labels of such a run has no write, so
no race of either kind, and **the hypothesis of DRF-SC under the rule holds of the two readers**
(`twoReaders_accepted`), for every choice of values, where the hypothesis over the runs continued
arbitrarily after UB rejects them (`twoReaders_rejected`). DRF-SC under the rule then applies to
their behaviours judged letter-first (`twoReaders_drf`, through `Binding.drf_sc_ruleAT`). -/

open FVM.Tests.Memory.Binding.RaceVal (RCtl twoR TP trInv_reachS trInv_fault)

/-- The toy's SC mode is atomic, releases and acquires. -/
instance : ScLaws ToyRC11.Mode where
  sc_atomic m h := by cases m <;> first | rfl | cases h
  sc_rel m h := by cases m <;> first | rfl | cases h
  sc_acq m h := by cases m <;> first | rfl | cases h

/-- The toy bound to RC11 (C++11 release sequence), the binding `Br` puts under the rule. -/
abbrev Bt : Binding (Req ToyRC11.Mode) Empty Empty ToyRC11.Mode Nat Nat Empty :=
  FVM.Tests.Memory.Binding.ToyRC11.B RC11.rs11

/-- **No label of the graph of a log whose memory events are plain reads of `x` writes or
synchronises**: they are plain reads, creations, joins and failed joins. -/
theorem lab_of_reads {lg : ToyRC11.Lg}
    (hR : ∀ e ∈ lg, ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s)) {e : Eid}
    {l : Lab ToyRC11.Mode Nat Nat Empty}
    (hl : (Bt.graph lg).lab e = some l) :
    l.isW = false ∧ l.md ModeClass.syncs = false := by
  obtain ⟨⟨t, q⟩, hq, hql⟩ := lab_poolGraph_mem _ _ _ hl
  obtain ⟨⟨i, q'⟩, hi, he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  cases q' with
  | mem a =>
    obtain ⟨v, s, rfl⟩ := hR _ hi a rfl
    simp [Binding.plab, PoolEv.labVia, Binding.alab, Access.lab, Lab.mapMd] at hql
    subst hql; exact ⟨rfl, rfl⟩
  | ev e => exact e.elim
  | spawn u kd =>
    cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> exact ⟨rfl, rfl⟩
  | join u => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; exact ⟨rfl, rfl⟩
  | badJoin u why =>
    cases why <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> exact ⟨rfl, rfl⟩
  | newBar u => simp [Binding.plab, PoolEv.labVia] at hql
  | detach u => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; exact ⟨rfl, rfl⟩
  | arrive u n kd =>
    cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> exact ⟨rfl, rfl⟩
  | leave u n => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; exact ⟨rfl, rfl⟩
  | drop u n kd => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; exact ⟨rfl, rfl⟩
  | badBar u why => simp [Binding.plab, PoolEv.labVia] at hql
  | test u n m =>
    cases m <;> simp [Binding.plab, PoolEv.labVia] at hql
    subst hql; exact ⟨rfl, rfl⟩
  | free u => simp [Binding.plab, PoolEv.labVia] at hql
  | rdv u e =>
    cases e with
    | meet n kd =>
      cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> exact ⟨rfl, rfl⟩
    | gathered n => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; exact ⟨rfl, rfl⟩
    | _ => simp [Binding.plab, PoolEv.labVia] at hql

/-- **A run of the two readers judged letter-first logs plain reads of `x` only.** -/
theorem twoR_reads {pick : {β : Type} → (q : Req ToyRC11.Mode β) → Nat → q.Ch} {po : POrc} {lg : ToyRC11.Lg}
    {A : List (Tid × Fault Empty)} (h : LetterFirst.Run (TP pick) po (Br.initCfg .m0) lg A) :
    ∀ e ∈ lg, ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s) := by
  cases h with
  | reach h => exact (trInv_reachS h).reads
  | ends h _ he hl => subst hl; exact (trInv_fault (trInv_reachS h) he).reads

/-- **A graph whose labels write nothing has no race of either kind**: both need a write. -/
theorem raceFreeA_of_noWrite {G : Graph ToyRC11.Mode Nat Nat Empty}
    (h : ∀ e l, G.lab e = some l → l.isW = false) : G.RaceFreeA RC11.rs11 := by
  have hw : ∀ e, ¬ G.isW e := fun e ⟨l, hl, hW⟩ => by rw [h e l hl] at hW; cases hW
  rintro a b (⟨-, -, hab, -⟩ | ⟨-, -, hab, -⟩) <;> exact hab.elim (hw a) (hw b)

/-- **The hypothesis of DRF-SC under the rule, over the runs judged letter-first, holds of the two
readers**, races of either kind counted, for every choice of values: no such run writes. -/
theorem twoReaders_accepted (pick : {β : Type} → (q : Req ToyRC11.Mode β) → Nat → q.Ch) :
    ScRuleFreeA (Br.RunLabsT twoR pick .m0) ((InitConv.init fun _ => 0).ScOnO fun _ => True)
      RC11.rs11 (Lab.ReadsVal 7) := by
  rintro H ⟨lg, ⟨po, A, hr⟩, hlab⟩ - - -
  exact raceFreeA_of_noWrite fun e l hl =>
    (lab_of_reads (twoR_reads hr) (hlab ▸ hl : (Br.graph lg).lab e = some l)).1

/-- So the plain hypothesis holds too: race-freedom of either kind implies race-freedom. -/
example (pick : {β : Type} → (q : Req ToyRC11.Mode β) → Nat → q.Ch) :
    ScRuleFree (Br.RunLabsT twoR pick .m0) ((InitConv.init fun _ => 0).ScOnO fun _ => True)
      RC11.rs11 (Lab.ReadsVal 7) :=
  fun H hH hW hok hc => (twoReaders_accepted pick H hH hW hok hc).raceFree

/-- **DRF-SC under the rule for the two readers' behaviours judged letter-first**
(`Binding.drf_sc_ruleAT`): each is race-free of either kind, no read gets the rule's value,
and SC under the rule accepts its log as a whole. -/
theorem twoReaders_drf (pick : {β : Type} → (q : Req ToyRC11.Mode β) → Nat → q.Ch) (po : POrc)
    {lg : ToyRC11.Lg} {β : Behaviour Empty} (h : Br.BehavesT twoR pick po .m0 lg β) :
    (Bt.graph lg).RaceFreeA RC11.rs11 ∧
      (∀ r, ¬ (Bt.graph lg).RacyRead
        ((RC11.hb RC11.rs11).den (Bt.graph lg)) r) ∧
      Bt.CG ((SC.splitInit (fun _ => 0) : SplitModel ToyRC11.Mode Nat Nat Empty).raceVal
        RC11.rs11 (Lab.ReadsVal 7)).toModel lg := by
  obtain ⟨⟨po', A, hr⟩, hw⟩ := Binding.BehavesT.runLogT h
  have hsync : (Bt.graph lg).ScModes :=
    fun e l hl hs => by rw [(lab_of_reads (twoR_reads hr) hl).2] at hs; cases hs
  have h' := Binding.drf_sc_ruleAT (.init fun _ => 0) (fun _ _ => False) rfl rs11_lock rs11_rule
    (twoReaders_accepted pick).gateFree h hsync.lockModes (fun _ _ => (ordFree_none _).atomic)
    (.inl rfl)
  exact ⟨h'.1, h'.2.2.1, Binding.cg_of_scOn (.init fun _ => 0)
    (Binding.raceVal_wcons.mp hw).1 h'.2.2.1 h'.2.2.2.2⟩

/-! ## Thread ends: labels that order only causally, and no causal edge

Two threads meet at phase `0` of a barrier and leave it, then end, each dropping from the barrier
unsynchronised at phase `1` (`endsLog`, a log of `Br`). The drops order only causally
(`ends_causal`), so `Graph.cau_eq_empty_of` cannot give `ScRuleFreeA.scOnO_of_sc` its hypothesis on
causal edges; no event leaves phase `1`, so the log's labels meet `Graph.NoLeaveLabs`
(`ends_noLeaveLabs`) and its graph meets `Graph.NoLeave` (`ends_noLeave`, by
`Binding.graph_noLeave`). Over the label functions whose labels are the log's, the hypothesis over
SC executions, which holds since no such graph writes, gives the one over executions SC accepts but
for the causal axiom (`ends_scOnO`, by `ScRuleFreeA.scOnO_of_sc_noLeave`). -/

/-- **Two threads meet, then end**: each arrives at and leaves phase `0` of barrier `[5]`, then
drops from it, unsynchronised, at phase `1`. -/
def endsLog : List (Ev Empty (Access Nat Nat Br.AMd)) :=
  [([], .arrive [5] 0), ([0], .arrive [5] 0), ([], .leave [5] 0 (some 0)), ([0], .leave [5] 0 (some 0)),
    ([], .drop [5] 1 .unsync), ([0], .drop [5] 1 .unsync)]

/-- the labels of `endsLog` -/
abbrev endsLabs : List (Lab ToyRC11.Mode Nat Nat Empty) := endsLog.filterMap Br.lab

/-- the labels of `endsLog`, computed: the barrier is numbered `b` -/
theorem endsLabs_eq : let b := Tid.enc [5]
    endsLabs = [.arrive b 0, .arrive b 0, .leave b 0 (some 0), .leave b 0 (some 0), .drop b 1 .unsync,
      .drop b 1 .unsync] := rfl

/-- **The log's labels order nothing causally**: no unsynchronised spawn, no detach, and the
drops are at phase `1`, which no event leaves. -/
theorem ends_noLeaveLabs : Graph.NoLeaveLabs (· ∈ endsLabs) := by
  rw [endsLabs_eq]; refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all <;> (intros; omega)

/-- **So the log's graph meets `NoLeave`** (`Binding.graph_noLeave`). -/
theorem ends_noLeave : (Br.graph endsLog).NoLeave :=
  Br.graph_noLeave (ends_noLeaveLabs.mono fun _ h => List.mem_filterMap.mpr h)

/-- **`Graph.cau_eq_empty_of` does not apply**: the main thread's drop orders only causally. -/
theorem ends_causal : (Br.graph endsLog).has Lab.isCausal ⟨0, 2⟩ := ⟨_, rfl, rfl⟩

/-- **DRF-SC's hypothesis over SC executions gives the one without the causal axiom on the
thread ends' labels** (`ScRuleFreeA.scOnO_of_sc_noLeave`): every graph with the log's labels meets
`Graph.NoLeave` (`Graph.NoLeave.of_labs`), and none writes, so it has no race. -/
theorem ends_scOnO (i : InitConv Nat Nat) (ok : Lab ToyRC11.Mode Nat Nat Empty → Prop) :
    ScRuleFreeA (fun L => ∀ e l, L e = some l → l ∈ endsLabs) (i.ScOnO fun _ => True) RC11.rs11
      ok :=
  ScRuleFreeA.scOnO_of_sc_noLeave (fun _ hP => Graph.NoLeave.of_labs ends_noLeaveLabs hP)
    fun _ hP _ _ _ => raceFreeA_of_noWrite fun e l hl => by
      have h := hP e l hl
      rw [endsLabs_eq] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Thread ends after a barrier that orders a write before a read

Thread `0` writes `x := 1` plainly and arrives at phase `0` of a barrier; thread `1` arrives,
leaves the phase, and reads `x` plainly; both end, dropping from the barrier unsynchronised at
phase `1` (`mbLog`, a log of `Br`). The drops order only causally, so the hypothesis on causal
edges of `ScRuleFreeA.scOnO_of_sc` comes from `Graph.NoLeave` (`mb_noLeave`, by
`Binding.graph_noLeave`). Here race freedom is the barrier's: in every graph with the log's labels,
the write comes before the read in program order through the barrier's edge (`mb_po`), so the two
accesses do not race (`mb_free`), and `ScRuleFreeA.scOnO_of_sc_noLeave` carries that to the
executions SC accepts but for the causal axiom (`mb_scOnO`). -/

/-- **A write ordered before a read by a barrier, then two thread ends.** -/
def mbLog : List (Ev Empty (Access Nat Nat Br.AMd)) :=
  [([], .mem (.write 0 1 (.plain, none))), ([], .arrive [5] 0), ([0], .arrive [5] 0),
    ([], .leave [5] 0 (some 0)), ([0], .leave [5] 0 (some 0)), ([0], .mem (.read 0 1 (.plain, none))),
    ([], .drop [5] 1 .unsync), ([0], .drop [5] 1 .unsync)]

/-- the threads of `mbLog`'s graph, computed: the barrier is numbered `b` -/
theorem mb_thr : let b := Tid.enc [5]
    (Br.graph mbLog).thr = [[.wr .plain 0 1, .arrive b 0, .leave b 0 (some 0), .drop b 1 .unsync],
      [.arrive b 0, .leave b 0 (some 0), .rd .plain 0 1, .drop b 1 .unsync]] := rfl

/-- **The log's labels order nothing causally**: its drops are at phase `1`, which no event
leaves. -/
theorem mb_noLeaveLabs : Graph.NoLeaveLabs (· ∈ mbLog.filterMap Br.lab) := by
  rw [show mbLog.filterMap Br.lab = [.wr .plain 0 1, .arrive (Tid.enc [5]) 0,
    .arrive (Tid.enc [5]) 0, .leave (Tid.enc [5]) 0 (some 0), .leave (Tid.enc [5]) 0 (some 0), .rd .plain 0 1,
    .drop (Tid.enc [5]) 1 .unsync, .drop (Tid.enc [5]) 1 .unsync] from rfl]
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all <;> (intros; omega)

/-- **So its graph meets `NoLeave`** (`Binding.graph_noLeave`). -/
theorem mb_noLeave : (Br.graph mbLog).NoLeave :=
  Br.graph_noLeave (mb_noLeaveLabs.mono fun _ h => List.mem_filterMap.mpr h)

/-- **The barrier orders the write before the read**: in program order, through thread `0`'s
arrival and thread `1`'s leave, in every graph with the log's labels. -/
theorem mb_po {H : Graph ToyRC11.Mode Nat Nat Empty} (hP : H.lab = (Br.graph mbLog).lab) :
    H.po ⟨0, 0⟩ ⟨1, 2⟩ := by
  rw [Graph.po_eq_of_lab hP]
  have h1 : (Br.graph mbLog).poStep ⟨0, 0⟩ ⟨0, 1⟩ := ⟨_, _, rfl, rfl, by decide⟩
  have h2 : (Br.graph mbLog).poStep ⟨0, 1⟩ ⟨1, 1⟩ := ⟨_, _, rfl, rfl, by decide⟩
  have h3 : (Br.graph mbLog).poStep ⟨1, 1⟩ ⟨1, 2⟩ := ⟨_, _, rfl, rfl, by decide⟩
  exact .tail (.tail (.single h1) h2) h3

/-- the accesses of a graph with the log's labels: the write and the read -/
theorem mb_loc {H : Graph ToyRC11.Mode Nat Nat Empty} (hP : H.lab = (Br.graph mbLog).lab) :
    ∀ e x, H.loc? e = some x → e = ⟨0, 0⟩ ∨ e = ⟨1, 2⟩ := by
  rintro ⟨t, i⟩ x hx
  rw [Graph.loc?, hP, Graph.lab, mb_thr] at hx
  match t, i, hx with
  | 0, 0, _ => exact .inl rfl
  | 1, 2, _ => exact .inr rfl
  | 0, 1, hx | 0, 2, hx | 0, 3, hx | 0, _ + 4, hx | 1, 0, hx | 1, 1, hx | 1, 3, hx
  | 1, _ + 4, hx | _ + 2, _, hx => simp [Lab.loc?] at hx

/-- **No graph with the log's labels races**: its two accesses are ordered by happens-before. -/
theorem mb_free {H : Graph ToyRC11.Mode Nat Nat Empty} (hP : H.lab = (Br.graph mbLog).lab) :
    H.RaceFreeA RC11.rs11 := by
  have hwr := RC11.po_sub_hb RC11.rs11 _ _ (mb_po hP)
  rintro a b (⟨hne, ⟨x, ha, hb⟩, -, -, hab, hba⟩ | ⟨hne, ⟨x, ha, hb⟩, -, -, hab, hba⟩) <;>
    rcases mb_loc hP a x ha with rfl | rfl <;> rcases mb_loc hP b x hb with rfl | rfl <;>
    first | exact hne rfl | exact hab hwr | exact hba hwr

/-- **DRF-SC's hypothesis without the causal axiom, from race freedom the barrier gives**
(`ScRuleFreeA.scOnO_of_sc_noLeave`): over the label function of the log's graph, every graph meets
`Graph.NoLeave` and none races. -/
theorem mb_scOnO (i : InitConv Nat Nat) (ok : Lab ToyRC11.Mode Nat Nat Empty → Prop) :
    ScRuleFreeA (fun L => L = (Br.graph mbLog).lab) (i.ScOnO fun _ => True) RC11.rs11 ok :=
  ScRuleFreeA.scOnO_of_sc_noLeave
    (fun _ hP => Graph.NoLeave.of_labs mb_noLeaveLabs fun e l he => by
      rw [hP] at he
      obtain ⟨q, hq, hl⟩ := lab_poolGraph_mem _ _ _ he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq
      exact List.mem_filterMap.mpr ⟨e', he', hl⟩)
    fun _ hP _ _ _ => mb_free hP

/-! ## Thread ends after release/acquire message passing

Thread `0` writes `d := 1` plainly (location `1`), then `f := 1` with release (location `0`), and
ends; thread `1` reads `f = 1` with acquire, then `d = 1` plainly, and ends; each end is an
unsynchronised drop from barrier `5` at phase `0`, which no event leaves (`mpeThr`). Memories start
at `0`. Race freedom here comes from reads-from, not from the labels: the graph whose reads have no
source races (`mpeG_racyA`), while every SC execution with these labels is race-free
(`mpe_sc_free`): the flag read races with nothing, so it keeps its source, which the initial value
`0` makes the release write, and that synchronises. The drops order only causally (`mpe_causal`),
so `ScRuleFreeA.scOnO_of_sc` needs `Graph.NoLeave` (`mpe_noLeave`) to carry that race freedom to
the executions SC accepts but for the causal axiom (`mpe_scOnO`, by
`ScRuleFreeA.scOnO_of_sc_noLeave`). -/

section Mpe
open _root_.FVM.Memory.Binding.DRF (racyA_of_check)

/-- release/acquire message passing, then two thread ends -/
def mpeThr : Thr :=
  [[.wr .na 1 1, .wr .rel 0 1, .drop 5 0 .unsync], [.rd .acq 0 1, .rd .na 1 1, .drop 5 0 .unsync]]

/-- the graph whose reads have no source -/
abbrev mpeG : Gr := mkG mpeThr [] []

/-- **Some graph with these labels races**: the acquire read has no source, so the release write
synchronises with nothing, and the data read races with the data write. -/
theorem mpeG_racyA : ¬ mpeG.RaceFreeA RC11.rs11 :=
  racyA_of_check (by decide +kernel) (by decide +kernel)

/-- **`Graph.cau_eq_empty_of` does not apply**: thread `0`'s drop orders only causally. -/
theorem mpe_causal : mpeG.has Lab.isCausal ⟨0, 2⟩ := ⟨_, rfl, rfl⟩

/-- the labels of a graph with `mpeG`'s, position by position -/
theorem mpe_lab {H : Gr} (hP : H.lab = mpeG.lab) : ∀ e l, H.lab e = some l →
    (e = ⟨0, 0⟩ ∧ l = .wr .na 1 1) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .rel 0 1) ∨
      (e = ⟨1, 0⟩ ∧ l = .rd .acq 0 1) ∨ (e = ⟨1, 1⟩ ∧ l = .rd .na 1 1) ∨ l = .drop 5 0 .unsync := by
  rintro ⟨t, i⟩ l h
  rw [hP] at h
  rcases t with _ | _ | t <;> rcases i with _ | _ | _ | i <;>
    simp [mpeThr, Graph.lab, mkG] at h <;> subst h <;> simp

/-- **No event leaves the drops' phase**: every graph with these labels meets `Graph.NoLeave`. -/
theorem mpe_noLeave {H : Gr} (hP : H.lab = mpeG.lab) : H.NoLeave :=
  Graph.NoLeave.of_labs (S := (· ∈ ([.wr .na 1 1, .wr .rel 0 1, .rd .acq 0 1, .rd .na 1 1,
      .drop 5 0 .unsync] : List L)))
    (by refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all)
    fun e l h => by
      rcases mpe_lab hP e l h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | rfl <;> simp

/-- **The SC executions with these labels are race-free**, under initial values `0`: the flag
read races with nothing (both flag accesses are atomic), so it keeps its source, which cannot be
missing (it reads `1`, not the initial `0`) and is the release write, which synchronises with it. -/
theorem mpe_sc_free (ok : L → Prop) :
    ScRuleFreeA (fun L => L = mpeG.lab)
      ((InitConv.init fun _ => 0 : InitConv Nat Nat).sc : SplitModel Mo Nat Nat Empty).cons
      RC11.rs11 ok := by
  intro H hP hW hok _hca
  have h00 : H.lab ⟨0, 0⟩ = some (.wr .na 1 1) := by rw [hP]; rfl
  have h01 : H.lab ⟨0, 1⟩ = some (.wr .rel 0 1) := by rw [hP]; rfl
  have h10 : H.lab ⟨1, 0⟩ = some (.rd .acq 0 1) := by rw [hP]; rfl
  have h11 : H.lab ⟨1, 1⟩ = some (.rd .na 1 1) := by rw [hP]; rfl
  -- the accesses: the data write, a flag access (atomic), the data read
  have hloc : ∀ e x, H.loc? e = some x →
      (e = ⟨0, 0⟩ ∧ x = 1) ∨ (x = 0 ∧ H.IsAtomic e) ∨ (e = ⟨1, 1⟩ ∧ x = 1) := by
    intro e x hx
    unfold Graph.loc? at hx
    cases hl : H.lab e with
    | none => rw [hl] at hx; cases hx
    | some l =>
      rw [hl] at hx
      rcases mpe_lab hP e l hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · exact .inl ⟨rfl, by simpa [Lab.loc?] using hx.symm⟩
      · exact .inr (.inl ⟨by simpa [Lab.loc?] using hx.symm, _, hl, rfl⟩)
      · exact .inr (.inl ⟨by simpa [Lab.loc?] using hx.symm, _, hl, rfl⟩)
      · exact .inr (.inr ⟨rfl, by simpa [Lab.loc?] using hx.symm⟩)
      · simp [Lab.loc?] at hx
  have hy : H.loc? ⟨1, 0⟩ = some 0 := by simp [Graph.loc?, h10, Lab.loc?]
  have hat0 : ∀ c, H.loc? c = some 0 → H.IsAtomic c := fun c hc => by
    rcases hloc c 0 hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    · exact h
    · cases h
  -- the flag read races with nothing: every access to `f` is atomic
  have hnr : ¬ H.RacyRead ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ := by
    rintro ⟨-, a, b, ha, hb, hr⟩
    obtain ⟨-, -, -, hat, -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) _ a b)
    have hl0 : ∀ c, (c = ⟨1, 0⟩ ∨ H.MaySee ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ c) →
        H.loc? c = some 0 := by
      rintro c (rfl | ⟨-, ⟨z, h1, h2⟩, -⟩)
      · exact hy
      · rw [hy] at h1; cases h1; exact h2
    exact hat ⟨hat0 a (hl0 a ha), hat0 b (hl0 b hb)⟩
  -- so it keeps its source, the release write, which synchronises with it
  have hmp : (RC11.hb RC11.rs11).den H ⟨0, 0⟩ ⟨1, 1⟩ := by
    obtain ⟨-, G'', -, ⟨-, hrf, hlab⟩, hc⟩ := hok
    have hl'' : G''.lab ⟨1, 0⟩ = some (.rd .acq 0 1) := by
      rw [(hlab _).resolve_right fun ⟨hs, _⟩ => hnr hs, h10]
    cases hsrc : H.rf ⟨1, 0⟩ with
    | none =>
      have := (InitConv.scOn_none_iff.mpr hc).2 ⟨1, 0⟩ 0 1 (by rw [hrf _ hnr, hsrc])
        (by simp [Graph.loc?, hl'', Lab.loc?]) (by simp [hl'', Lab.rval?])
      cases this
    | some w =>
      obtain ⟨-, ⟨lw, hlw, hwW⟩, z, hz1, hz2⟩ := hW.rf_dom _ _ hsrc
      rcases mpe_lab hP w lw hlw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · simp [Graph.loc?, h10, h00, Lab.loc?] at hz1 hz2 <;> omega
      · exact RC11.hb_of_mp (w := ⟨0, 1⟩) (r := ⟨1, 0⟩) (sb_po ⟨rfl, by decide, mem_of_lab h01⟩)
          (RC11.sw_of_rf (RC11.rs11_refl h01 rfl) h01 rfl h10 rfl rfl hsrc rfl)
          (sb_po ⟨rfl, by decide, mem_of_lab h11⟩)
      all_goals cases hwW
  intro a b hab
  rcases hab with ⟨hne, ⟨x, hxa, hxb⟩, -, hat, hab, hba⟩ | hap
  · rcases hloc a x hxa with ⟨ha1, hx1⟩ | ⟨hx1, ha1⟩ | ⟨ha1, hx1⟩ <;>
      rcases hloc b x hxb with ⟨hb1, hx2⟩ | ⟨hx2, hb1⟩ | ⟨hb1, hx2⟩
    · exact hne (ha1.trans hb1.symm)
    · omega
    · subst ha1 hb1; exact hab hmp
    · omega
    · exact hat ⟨ha1, hb1⟩
    · omega
    · subst ha1 hb1; exact hba hmp
    · omega
    · exact hne (ha1.trans hb1.symm)
  · exact Graph.apartFree_of (fun _ _ => rfl) _ a b hap

/-- **DRF-SC's hypothesis without the causal axiom, from the SC executions' race freedom**
(`ScRuleFreeA.scOnO_of_sc_noLeave`): the drops are causal labels, and every graph with these labels
meets `Graph.NoLeave`, so has no causal edge. -/
theorem mpe_scOnO (ok : L → Prop) :
    ScRuleFreeA (fun L => L = mpeG.lab) ((InitConv.init fun _ => 0).ScOnO fun _ => True)
      RC11.rs11 ok :=
  ScRuleFreeA.scOnO_of_sc_noLeave (fun _ hP => mpe_noLeave hP) (mpe_sc_free ok)

end Mpe

end FVM.Tests.Memory.Binding.DRF.Rule
