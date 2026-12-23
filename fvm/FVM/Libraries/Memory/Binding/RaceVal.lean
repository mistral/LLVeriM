import FVM.Libraries.Memory.Binding.Whole
import FVM.Libraries.Memory.Binding.DRF.Basic

/-!
# The race rule of C11's shape: a racing read gets the instance's value, on whole runs

A race rule (`RaceRule`, `FVM.Libraries.Memory.Binding.RaceRule`) is of **C11's shape** over a
release sequence `rs` (`RaceRule.C11`, defined there with the rule below) when it measures races
with **RC11's** happens-before over `rs` (program order and synchronisation, `RC11.hb`) and two
accesses act together exactly when both are atomic and their modes are not apart
(`ModeClass.apart`). The rule of that shape under which a racing read, or a read that may see writes
racing with each other, gets a value the instance gives it (poison, for one whose values have it) is
`RaceRule.raceVal rs ok`. Whether a read races can depend on a write later in the run, so the rule
judges whole runs (`FVM.Libraries.Memory.Binding.Whole`). Races are measured with RC11's
happens-before whatever model the binding runs: under SC's `(po ∪ rf)⁺` a read that reads from a
racing write is ordered after it and looks race-free.

* **The bridge to DRF-SC's race** (`RaceRule.C11.raceR_iff`, `RaceRule.C11.racyReadR_iff`): under a
  rule of C11's shape, two accesses race exactly when they have a data race or an apart race under
  RC11's happens-before (`Graph.RaceA`), and a racing read is `Graph.RacyRead`'s. The DRF-SC
  theorems keep that notion of race (`Graph.RaceFree`, `FVM.Libraries.Memory.Binding.DRF.Basic`) as
  their hypothesis, apart from the binding's rule: measured with a rule under which nothing races
  (`RaceRule.none`), every program would be race-free and DRF-SC false.
* **A racing read** (`Graph.RacyRead`): two accesses among the read and the writes it may see
  (`Graph.MaySee`) race (`Graph.Race`) or race apart (`Graph.ApartRace`: their modes are apart, so
  they do not act atomically together though both may be atomic), a write-write race among those
  writes included.
* **The rule's check** (`Graph.RaceValOk`): every racing read names no source and carries a label
  the instance allows (`ok`; `Lab.ReadsVal p` makes it read the value `p`); and the model accepts
  the graph once each racing read is given some value and some source (`Graph.RevalAt`), everything
  else unchanged. A racing read names no source, so it synchronises with no write; the model sees it
  as a read of its own choice, so the rule constrains it only through its label. It is the generic
  check (`Graph.RaceRuleOk`) at a rule of C11's shape (`Graph.raceRuleOk_iff_raceValOk`).
* **As a model** (`SplitModel.raceVal`): the model under the rule (`SplitModel.underRule`), all of
  it the whole-run part, its happens-before RC11's; its consistency is the check
  (`SplitModel.raceVal_cons_iff`). **As a binding** (`Binding.raceVal`): the binding under the rule
  (`Binding.ofRule`), its model the model under the rule and its rule the rule, so what a race does
  is said once. Its whole-run judgement (`Binding.raceVal_wcons`), behaviours
  (`Binding.BehavesW`), the UB arbitrary continuation reports (`reportsW_iff`) and the soundness of
  arbitrary continuation (`arb_sound_whole`) are those of `FVM.Libraries.Memory.Binding.Whole`; it
  has no race behaviour (`Binding.raceVal_no_race`). **Judged letter-first** (`Binding.BehavesT`,
  `Binding.letterFirst_reports_iff`, `Binding.letterFirst_sound_whole`), a write a thread would log after its UB is
  in no run, so it makes no read racing (the two readers, `FVM.Tests.Memory.Binding.RaceVal`,
  `twoReaders_no_ub_letter`; docs: pool, "Letter-first").
* **What it changes** (`Binding.WCons.racy_ok`): in a log consistent as a whole, every racing read
  names no source and carries the instance's label; **and nothing else**: on a log with no race
  and no apart race the rule is the model (`Binding.raceVal_wcons_iff`, for a model that reads
  only events). A race-free graph with no apart race has no racing read
  (`RaceFree.not_racyRead_of`); an instance with no apart modes has no apart race
  (`Graph.apartFree_of`).

Not here: a read that no write happens before (the model's sourceless-read rule, or initial
values, says what it reads), and infinite runs, whose closed finite prefixes may race less than
the run (the infinite form of the judgement checks the rule on each).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-- **The label reads the value `p`**: the instance's label of a racing read, for an instance whose
racing reads read `p` (poison, for one whose values have it). -/
def Lab.ReadsVal (p : V) (l : Lab Md X V O) : Prop := l.rval? = some p

instance [DecidableEq V] (p : V) (l : Lab Md X V O) : Decidable (Lab.ReadsVal p l) :=
  inferInstanceAs (Decidable (l.rval? = some p))

namespace Graph

variable (G : Graph Md X V O)

section Race
variable [ModeClass Md]

/-- **A racing read** under `hb`: two accesses among the read and the writes it may see race,
or race apart (their modes are apart, `Graph.ApartRace`). -/
def RacyRead (hb : Rel) (r : Eid) : Prop :=
  G.isR r ∧ ∃ a b, (a = r ∨ G.MaySee hb r a) ∧ (b = r ∨ G.MaySee hb r b) ∧
    (G.Race hb a b ∨ G.ApartRace hb a b)

/-- **Consistency under the race rule**: every racing read under `hb` names no source and carries
a label `ok` allows; and the model (`cons`) accepts the well-formed graph with each racing read
given some value and some source. -/
def RaceValOk (cons : Graph Md X V O → Prop) (hb : Rel) (ok : Lab Md X V O → Prop) : Prop :=
  (∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l) ∧
    ∃ G', G'.Wf ∧ G.RevalAt (G.RacyRead hb) G' ∧ cons G'

variable {G}

/-- A graph with a racing read and no apart race has a race. -/
theorem RacyRead.racy {hb : Rel} {r : Eid} (h : G.RacyRead hb r) (hap : G.ApartFree hb) :
    G.Racy hb :=
  let ⟨_, a, b, _, _, hr⟩ := h
  hr.elim (fun hr => ⟨a, b, hr⟩) fun hr => absurd hr (hap a b)

/-- **On a graph with no racing read the rule is the model**, for a model that reads only events. -/
theorem raceValOk_iff {cons : Graph Md X V O → Prop} {hb : Rel} {ok : Lab Md X V O → Prop}
    (hext : ReadsEvents cons) (hW : G.Wf) (h : ∀ r, ¬ G.RacyRead hb r) :
    G.RaceValOk cons hb ok ↔ cons G := by
  constructor
  · rintro ⟨-, G', -, ⟨hco, hrf, hl⟩, hc⟩
    refine hext G' G (funext fun e => ?_) (funext fun e => hrf e (h e)) hco hc
    rcases hl e with he | ⟨hs, -⟩
    · exact he
    · exact absurd hs (h e)
  · intro hc
    exact ⟨fun r hr => absurd hr (h r), G, hW, RevalAt.refl G _, hc⟩

/-- A race-free graph with no apart race has no racing read. -/
theorem RaceFree.not_racyRead_of [DecidableEq X] {rs : RE Md X V O} (h : G.RaceFree rs)
    (hap : G.ApartFree ((RC11.hb rs).den G)) (r : Eid) : ¬ G.RacyRead ((RC11.hb rs).den G) r :=
  fun hr => h (hr.racy hap)

/-- **Two accesses to one location of a graph whose events are all in one thread are ordered by
happens-before**: by program order, which happens-before contains (`RC11.po_sub_hb`). -/
theorem hb_of_oneThread [DecidableEq X] (rs : RE Md X V O) {t : Nat}
    (h : ∀ e, G.mem e → e.tid = t) {a b : Eid} (hab : a ≠ b) (hl : G.sameLoc a b) :
    (RC11.hb rs).den G a b ∨ (RC11.hb rs).den G b a := by
  obtain ⟨x, ha, hb⟩ := hl
  have hma : G.mem a := by
    cases hl : G.lab a with
    | none => simp [Graph.loc?, hl] at ha
    | some l => exact mem_of_lab hl
  have hmb : G.mem b := by
    cases hl : G.lab b with
    | none => simp [Graph.loc?, hl] at hb
    | some l => exact mem_of_lab hl
  have ht : a.tid = b.tid := (h a hma).trans (h b hmb).symm
  have hi : a.idx ≠ b.idx := fun hi => hab (by cases a; cases b; simp_all)
  rcases Nat.lt_or_gt_of_ne hi with hi | hi
  · exact .inl (RC11.po_sub_hb rs a b (.single (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hmb⟩))))
  · exact .inr (RC11.po_sub_hb rs b a (.single (Graph.poStep_iff_union.mpr (.inl ⟨ht.symm, hi, hma⟩))))

/-- **A graph whose events are all in one thread is race-free** (`hb_of_oneThread`). -/
theorem RaceFree.of_oneThread [DecidableEq X] (rs : RE Md X V O) {t : Nat}
    (h : ∀ e, G.mem e → e.tid = t) : G.RaceFree rs := by
  rintro ⟨a, b, hab, hl, -, -, h1, h2⟩
  exact (hb_of_oneThread rs h hab hl).elim h1 h2

/-- **Nor has it an apart race** (`hb_of_oneThread`). -/
theorem ApartFree.of_oneThread [DecidableEq X] (rs : RE Md X V O) {t : Nat}
    (h : ∀ e, G.mem e → e.tid = t) : G.ApartFree ((RC11.hb rs).den G) := by
  rintro a b ⟨hab, hl, -, -, h1, h2⟩
  exact (hb_of_oneThread rs h hab hl).elim h1 h2

end Race

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding.RaceRule.C11

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph

variable {Md X V O : Type} [ModeClass Md] {r : RaceRule Md X V O} {rs : RE Md X V O}
  {G : Graph Md X V O}

/-- **Under a rule of C11's shape a race is a data race or an apart race** (`Graph.RaceA`) under
RC11's happens-before: not acting together is being not both atomic, or apart. -/
theorem raceR_iff (h : r.C11 rs) {a b : Eid} :
    G.RaceR r a b ↔ G.RaceA ((RC11.hb rs).den G) a b := by
  unfold Graph.RaceR Graph.RaceA Graph.Race Graph.ApartRace
  rw [h.hb]
  constructor
  · rintro ⟨hne, hl, hw, ⟨la, lb, ha, hb, ht⟩, h1, h2⟩
    rw [h.together] at ht
    by_cases hP : la.apart lb = true
    · exact .inr ⟨hne, hl, hw, ⟨la, lb, ha, hb, hP⟩, h1, h2⟩
    · refine .inl ⟨hne, hl, hw, fun ⟨⟨la', ha', hA⟩, ⟨lb', hb', hB⟩⟩ => ?_, h1, h2⟩
      rw [ha] at ha'; cases ha'; rw [hb] at hb'; cases hb'
      simp [hA, hB, hP] at ht
  · rintro (⟨hne, hl, hw, hna, h1, h2⟩ | ⟨hne, hl, hw, ⟨la, lb, ha, hb, hP⟩, h1, h2⟩)
    · obtain ⟨x, hx, hy⟩ := hl
      obtain ⟨la, ha, -⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨lb, hb, -⟩ := Option.bind_eq_some_iff.mp hy
      refine ⟨hne, ⟨x, hx, hy⟩, hw, ⟨la, lb, ha, hb, ?_⟩, h1, h2⟩
      rw [h.together]
      cases hA : la.md ModeClass.atomic <;> cases hB : lb.md ModeClass.atomic <;> simp only
        [Bool.false_and, Bool.true_and, Bool.and_false]
      exact absurd ⟨⟨la, ha, hA⟩, ⟨lb, hb, hB⟩⟩ hna
    · refine ⟨hne, hl, hw, ⟨la, lb, ha, hb, ?_⟩, h1, h2⟩
      rw [h.together, hP]
      simp

/-- **Under a rule of C11's shape a racing read is `Graph.RacyRead`'s** under RC11's
happens-before. -/
theorem racyReadR_iff (h : r.C11 rs) {rd : Eid} :
    G.RacyReadR r rd ↔ G.RacyRead ((RC11.hb rs).den G) rd := by
  unfold Graph.RacyReadR Graph.RacyRead
  rw [h.hb]
  refine and_congr_right fun _ => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => h.raceR_iff

/-- The racing reads of a rule of C11's shape, as a set of events. -/
theorem racyReadR_eq (h : r.C11 rs) : G.RacyReadR r = G.RacyRead ((RC11.hb rs).den G) :=
  funext fun _ => propext h.racyReadR_iff

end FVM.Memory.Binding.RaceRule.C11

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels

variable {Md X V O : Type} [ModeClass Md]

/-- **At a rule of C11's shape whose racing reads are checked on their labels, the generic check is
the race rule's** (`Graph.RaceValOk`). -/
theorem Graph.raceRuleOk_iff_raceValOk {G : Graph Md X V O} {r : RaceRule Md X V O}
    {rs : RE Md X V O} (h : r.C11 rs) {ok : Lab Md X V O → Prop} {cons : Graph Md X V O → Prop} :
    G.RaceRuleOk r (fun _ _ => ok) cons ↔ G.RaceValOk cons ((RC11.hb rs).den G) ok := by
  unfold Graph.RaceRuleOk Graph.RaceValOk
  rw [h.racyReadR_eq]

/-- **A model under the race rule**: the model `s` under `RaceRule.raceVal rs ok`
(`SplitModel.underRule`), races measured with RC11's happens-before over `rs`; all of it is the
whole-run part, the rule being judged on whole runs. -/
abbrev SplitModel.raceVal (s : SplitModel Md X V O) (rs : RE Md X V O) (ok : Lab Md X V O → Prop) :
    SplitModel Md X V O :=
  s.underRule (RaceRule.raceVal rs ok)

/-- **Consistency under the race rule is the rule's check** (`Graph.RaceValOk`). -/
theorem SplitModel.raceVal_cons_iff {s : SplitModel Md X V O} {rs : RE Md X V O}
    {ok : Lab Md X V O → Prop} {G : Graph Md X V O} :
    (s.raceVal rs ok).cons G ↔ G.RaceValOk s.cons ((RC11.hb rs).den G) ok :=
  ⟨fun h => (Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 rs ok)).mp h.2,
    fun h => ⟨trivial, (Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 rs ok)).mpr h⟩⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

namespace Binding

variable {Q : Type → Type} {Err E : Type} [ModeClass Md] [DecidableEq X]
  (b : Binding Q Err E Md X V O)

/-- **The binding under the race rule**: `b` under `RaceRule.raceVal rs ok` (`Binding.ofRule`), its
model the model under the rule (`SplitModel.raceVal`), races measured with RC11's happens-before
over `rs`, a racing read's label one `ok` allows, no race an error. -/
abbrev raceVal (rs : RE Md X V O) (ok : Lab Md X V O → Prop) : Binding Q Err E Md X V O :=
  b.ofRule (RaceRule.raceVal rs ok)

variable {b} {rs : RE Md X V O} {ok : Lab Md X V O → Prop}

/-- **The whole-run judgement under the race rule**: the graph of the whole log is well formed and
consistent under the rule. -/
theorem raceVal_wcons {L : List (Ev E (Access X V b.AMd))} :
    (b.raceVal rs ok).WCons L ↔
      (b.graph L).Wf ∧ (b.graph L).RaceValOk b.model.cons ((RC11.hb rs).den (b.graph L)) ok :=
  and_congr_right fun _ => SplitModel.raceVal_cons_iff

/-- **A racing read of a log consistent as a whole under the race rule names no source and carries
the instance's label** (`ok`): with `ok` = `Lab.ReadsVal p`, it reads `p`. -/
theorem WCons.racy_ok {L : List (Ev E (Access X V b.AMd))} (h : (b.raceVal rs ok).WCons L)
    {r : Eid} (hr : (b.graph L).RacyRead ((RC11.hb rs).den (b.graph L)) r) :
    (b.graph L).rf r = none ∧ ∃ l, (b.graph L).lab r = some l ∧ ok l :=
  (raceVal_wcons.mp h).2.1 r hr

/-- **On a log with no race and no apart race the race rule is the model**: the whole-run
judgements agree, for a model that reads only events. For an instance with no apart modes the
second hypothesis holds of every log (`Graph.apartFree_of`). -/
theorem raceVal_wcons_iff (hext : ReadsEvents b.model.cons) {L : List (Ev E (Access X V b.AMd))}
    (hfree : (b.graph L).RaceFree rs)
    (hap : (b.graph L).ApartFree ((RC11.hb rs).den (b.graph L))) :
    (b.raceVal rs ok).WCons L ↔ b.WCons L := by
  rw [raceVal_wcons]
  constructor
  · rintro ⟨hW, h⟩
    exact ⟨hW, (raceValOk_iff hext hW (hfree.not_racyRead_of hap)).mp h⟩
  · rintro ⟨hW, h⟩
    exact ⟨hW, (raceValOk_iff hext hW (hfree.not_racyRead_of hap)).mpr h⟩

/-- **Races under the race rule are RC11's, of either kind**: a log is racy exactly when its graph
has a data race or an apart race (`Graph.RaceFreeA`). -/
theorem raceVal_racy_iff {L : List (Ev E (Access X V b.AMd))} :
    (b.raceVal rs ok).Racy L ↔ ¬ (b.graph L).RaceFreeA rs := by
  unfold Binding.Racy Graph.RaceFreeA
  simp only [(RaceRule.raceVal_c11 rs ok).raceR_iff, Classical.not_forall, Classical.not_not]
  rfl

variable {C R : Type} {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
  {po : POrc} {c₀ : C}

/-- **Under the race rule a race is no behaviour of its own**: it gives values, not an error. -/
theorem raceVal_no_race {L : List (Ev E (Access X V b.AMd))} {k : FVM.Memory.ErrKind} :
    ¬ (b.raceVal rs ok).BehavesW p pick po c₀ L (.race k) :=
  no_raceW_of_err (b := b.raceVal rs ok) fun _ _ => rfl

end Binding

end FVM.Memory.Binding
