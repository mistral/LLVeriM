import FVM.Libraries.Memory.Binding.DRF.Laws
import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.RaceVal

/-!
# DRF-SC for any race measure: from one graph to a program

DRF-SC over a race measure that the language supplies, a `RaceRule` read only through its order
`hb` and its `together` (docs: bindings, "DRF-SC for any race measure"). The measure is a second
value of the type, apart from the binding's own rule: a rule says what a race does, the measure
which programs count as race-free. For C11's shape the two coincide up to the bridge of
`FVM.Libraries.Memory.Binding.RaceVal`; for an instruction set whose rule is `RaceRule.none` they
cannot, since under it nothing races (`Graph.raceFreeR_of_together`).

**Two hypotheses.**
* **H1, graph-level DRF-SC** (`GraphDrfSc`): every well-formed graph the model accepts with no
  race under the measure is SC-consistent. The five laws of
  `FVM.Libraries.Memory.Binding.DRF.Laws` give it (`graphDrfSc_of_laws`); RC11 with C11's measure,
  among the graphs whose synchronising events are SC, meets it (`RaceRule.C11.graphDrfSc`).
* **H2, the race witness** (`GraphProg.RaceWitness`): every racy graph of the program the model
  accepts has a racy SC graph of the program.

**The lift** (`GraphProg.drf_sc_of_witness`): if the SC graphs of a program are race-free under
the measure, H1 and H2 make every graph of it the model accepts race-free and SC-consistent. The
lift only composes the two: for one program, H2 holds exactly when race freedom of the SC graphs
gives race freedom of the model's graphs (`GraphProg.raceWitness_iff`). Its content is in
discharging H2 for every program from a property of the model's graphs alone, the prefix route
(`GraphProg.raceWitness_of_prefix`): a racy graph has a closed prefix whose labels, or the same
labels but for one receptive read given another value, a racy SC graph shows (`PrefixWitness`).
The program has those labels by P1 and P2 (`GraphProg`). A model and a measure that meet the
route's laws (`PrefixLaws`, `FVM.Libraries.Memory.Binding.DRF.Prefix`) have that property
(`PrefixLaws.prefixWitness`); RC11 with C11's measure, among the graphs whose synchronising events
are SC, meets them (`RaceRule.C11.prefixWitness`), so `drf_scA` is the lift's instance.

**What the hypotheses exclude.**
* **A measure must leave coherence out.** A measure whose order is transitive and contains
  `rf ∪ co ∪ fr` leaves no race on any well-formed graph (`Graph.raceFreeR_of_com_sub`); with a
  model that allows store buffering, H1 is then false. So is it for a measure under which every
  two accesses act together (`Graph.raceFreeR_of_together`), and for a model's own ordering
  relation that contains reads-from between plain accesses (RVWMO's `(ppo ∪ rfe)⁺` leaves load
  buffering race-free). The measure contains program order and synchronisation only
  (`FVM.Tests.Memory.Binding.DRF.Lift`).
* **The prefix route needs `po ∪ rf` to be acyclic.** In a graph with a `po ∪ rf` cycle a closed
  prefix that keeps one event of the cycle keeps all of it, so the first race is not found on a
  smaller graph. H2 for such a model needs another route, which this library does not give.
-/

namespace FVM.Concurrency.Graph

open FVM.Memory.Binding RE

variable {Md X V O : Type} {G : Graph Md X V O} {r : RaceRule Md X V O}

/-- **No race under the rule `r`** (`RaceR`): the race freedom DRF-SC asks, under a measure. -/
def RaceFreeR (G : Graph Md X V O) (r : RaceRule Md X V O) : Prop := ∀ a b, ¬ G.RaceR r a b

theorem isR_of_loc {b : Eid} {x : X} (hb : G.loc? b = some x) (hw : ¬ G.isW b) : G.isR b := by
  unfold Graph.loc? at hb
  cases hl : G.lab b with
  | none => simp [hl] at hb
  | some l =>
    rw [hl] at hb
    cases l <;> simp [Lab.loc?] at hb
    · exact ⟨_, hl, rfl⟩
    · exact absurd ⟨_, hl, rfl⟩ hw
    · exact ⟨_, hl, rfl⟩

/-- **A communication edge joins two accesses to one location, one a write.** -/
theorem com_conflict (hG : G.Wf) {a b : Eid} (h : (com : RE Md X V O).den G a b) :
    G.sameLoc a b ∧ (G.isW a ∨ G.isW b) := by
  rcases h with hrf | hco | ⟨-, w, hrf, hco⟩ | ⟨-, -, -, hW, hl⟩
  · obtain ⟨-, hw, hl⟩ := hG.rf_dom b a hrf
    exact ⟨sameLoc_symm hl, .inl hw⟩
  · obtain ⟨hw, -, hl⟩ := hG.co_dom a b hco
    exact ⟨hl, .inl hw⟩
  · obtain ⟨-, -, hl⟩ := hG.rf_dom a w hrf
    obtain ⟨-, hw, hl'⟩ := hG.co_dom w b hco
    exact ⟨sameLoc_trans hl hl', .inr hw⟩
  · exact ⟨hl, .inr hW⟩

/-- **A race-free graph orders its communication**: an edge of `rf ∪ co ∪ fr` between two events
of a well-formed graph with no race under `r` joins two accesses that act together, or `r.hb`
orders it one way. Law 2's race freedom (`DrfLaws.ofParts`), for a measure. -/
theorem RaceFreeR.com (hG : G.Wf) (h : G.RaceFreeR r) {a b : Eid}
    (hc : (com : RE Md X V O).den G a b) (hne : a ≠ b) :
    (∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ r.together a.tid la b.tid lb = true) ∨
      r.hb G a b ∨ r.hb G b a := by
  obtain ⟨⟨x, hxa, hxb⟩, hw⟩ := com_conflict hG hc
  obtain ⟨la, hla, -⟩ := Option.bind_eq_some_iff.mp hxa
  obtain ⟨lb, hlb, -⟩ := Option.bind_eq_some_iff.mp hxb
  by_cases hab : r.hb G a b
  · exact .inr (.inl hab)
  by_cases hba : r.hb G b a
  · exact .inr (.inr hba)
  refine .inl ⟨la, lb, hla, hlb, ?_⟩
  cases ht : r.together a.tid la b.tid lb
  · exact absurd ⟨hne, ⟨x, hxa, hxb⟩, hw, ⟨la, lb, hla, hlb, ht⟩, hab, hba⟩ (h a b)
  · rfl

/-- **A measure that contains communication leaves no race**: when `r.hb` is transitive and
contains `rf ∪ co ∪ fr`, any two conflicting accesses of a well-formed graph are joined by `co`,
`rf`, `fr` or `co ; rf`, so ordered. -/
theorem raceFreeR_of_com_sub (hG : G.Wf) (hcom : ∀ a b, (com : RE Md X V O).den G a b → r.hb G a b)
    (htr : ∀ a b c, r.hb G a b → r.hb G b c → r.hb G a c) : G.RaceFreeR r := by
  have key : ∀ a b, a ≠ b → G.sameLoc a b → G.isW a → r.hb G a b ∨ r.hb G b a := by
    intro a b hne hl hwa
    by_cases hwb : G.isW b
    · rcases hG.co_total a b hwa hwb hl hne with h | h
      · exact .inl (hcom a b (.inr (.inl h)))
      · exact .inr (hcom b a (.inr (.inl h)))
    · obtain ⟨x, hxa, hxb⟩ := hl
      have hrb : G.isR b := isR_of_loc hxb hwb
      cases hrf : G.rf b with
      | none =>
        exact .inr (hcom b a (.inr (.inr (.inr ⟨hne.symm, hrf, hrb, hwa, ⟨x, hxb, hxa⟩⟩))))
      | some w =>
        by_cases hwa' : w = a
        · subst hwa'; exact .inl (hcom w b (.inl hrf))
        · obtain ⟨-, hww, hlw⟩ := hG.rf_dom b w hrf
          have hlwa : G.sameLoc w a := sameLoc_trans (sameLoc_symm hlw) ⟨x, hxb, hxa⟩
          rcases hG.co_total w a hww hwa hlwa hwa' with h | h
          · exact .inr (hcom b a (.inr (.inr (.inl ⟨hne.symm, w, hrf, h⟩))))
          · exact .inl (htr a w b (hcom a w (.inr (.inl h))) (hcom w b (.inl hrf)))
  rintro a b ⟨hne, hl, hw, -, hab, hba⟩
  rcases hw with hw | hw
  · rcases key a b hne hl hw with h | h
    · exact hab h
    · exact hba h
  · rcases key b a (Ne.symm hne) (sameLoc_symm hl) hw with h | h
    · exact hba h
    · exact hab h

/-- **A measure under which every two accesses act together leaves no race.** -/
theorem raceFreeR_of_together (ht : ∀ t l t' l', r.together t l t' l' = true) : G.RaceFreeR r := by
  rintro a b ⟨-, -, -, ⟨la, lb, -, -, hf⟩, -, -⟩
  rw [ht] at hf; cases hf

end FVM.Concurrency.Graph

namespace FVM.Memory.Binding

open FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## The two hypotheses and the lift -/

/-- **H1, graph-level DRF-SC** of the model `cons` under the measure `r`: every well-formed graph
the model accepts with no race under `r` is SC-consistent. -/
def GraphDrfSc (cons : Graph Md X V O → Prop) (r : RaceRule Md X V O) (src : Sourceless) :
    Prop :=
  ∀ G : Graph Md X V O, G.Wf → cons G → G.RaceFreeR r → (SC.cat : Cat Md X V O).cons src G

/-- **H1 from the five laws**: graph-level DRF-SC holds when every well-formed graph the model
accepts with no race under `r` takes its sources' values, meets the sourceless rule, update
atomicity and the causal axiom, and meets the five laws with `r.hb` for some synchronising events
and order among them. -/
theorem graphDrfSc_of_laws {cons : Graph Md X V O → Prop} {r : RaceRule Md X V O}
    {src : Sourceless}
    (h : ∀ G : Graph Md X V O, G.Wf → cons G → G.RaceFreeR r →
      G.ValOk ∧ src.ok G ∧ Irrefl ((atomicity : RE Md X V O).den G) ∧
        (Cat.causalAx : Ax Md X V O).holds G ∧ ∃ (so : Rel) (sync : Eid → Prop),
          DrfLaws G.po ((com : RE Md X V O).den G) (r.hb G) so sync) :
    GraphDrfSc cons r src := fun G hG hc hfree =>
  let ⟨hval, hsrc, hat, hca, _, _, hl⟩ := h G hG hc hfree
  hl.sc_cons hval hsrc hat hca

section Program
variable [ModeClass Md]

/-- **The SC graphs of a program are race-free under the measure `r`.** -/
def GraphProg.ScRaceFreeR (P : GraphProg Md X V O) (r : RaceRule Md X V O) (src : Sourceless) :
    Prop :=
  ∀ H : Graph Md X V O, P.runs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H → H.RaceFreeR r

/-- **H2, the race witness** of the program `P` for the model `cons` under the measure `r`: every
racy graph of `P` the model accepts has a racy SC graph of `P`. -/
def GraphProg.RaceWitness (P : GraphProg Md X V O) (cons : Graph Md X V O → Prop)
    (r : RaceRule Md X V O) (src : Sourceless) : Prop :=
  ∀ G : Graph Md X V O, G.Wf → P.runs G.lab → cons G → ¬ G.RaceFreeR r →
    ∃ H : Graph Md X V O, P.runs H.lab ∧ H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧
      ¬ H.RaceFreeR r

/-- **DRF-SC for any race measure** (docs: bindings, "DRF-SC for any race measure"): if the SC
graphs of a program are race-free under the measure `r`, graph-level DRF-SC of the model (H1) and
the race witness (H2) make every graph of it the model accepts race-free and SC-consistent. -/
theorem GraphProg.drf_sc_of_witness {P : GraphProg Md X V O} {cons : Graph Md X V O → Prop}
    {r : RaceRule Md X V O} {src : Sourceless} (h1 : GraphDrfSc cons r src)
    (h2 : P.RaceWitness cons r src) (hdrf : P.ScRaceFreeR r src) {G : Graph Md X V O}
    (hP : P.runs G.lab) (hG : G.Wf) (hc : cons G) :
    G.RaceFreeR r ∧ (SC.cat : Cat Md X V O).cons src G := by
  have hfree : G.RaceFreeR r := Classical.byContradiction fun hr => by
    obtain ⟨H, hPH, hW, hsc, hr'⟩ := h2 G hG hP hc hr
    exact hr' (hdrf H hPH hW hsc)
  exact ⟨hfree, h1 G hG hc hfree⟩

/-- **H2 is, for one program, the race-freedom half of the conclusion**: it holds exactly when race
freedom of the SC graphs of `P` gives race freedom of the graphs of `P` the model accepts. -/
theorem GraphProg.raceWitness_iff {P : GraphProg Md X V O} {cons : Graph Md X V O → Prop}
    {r : RaceRule Md X V O} {src : Sourceless} :
    P.RaceWitness cons r src ↔ (P.ScRaceFreeR r src →
      ∀ G : Graph Md X V O, G.Wf → P.runs G.lab → cons G → G.RaceFreeR r) := by
  constructor
  · intro h2 hdrf G hG hP hc
    exact Classical.byContradiction fun hr => by
      obtain ⟨H, hPH, hW, hsc, hr'⟩ := h2 G hG hP hc hr
      exact hr' (hdrf H hPH hW hsc)
  · intro h G hG hP hc hr
    refine Classical.byContradiction fun hno => hr (h ?_ G hG hP hc)
    intro H hPH hW hsc
    exact Classical.byContradiction fun hr' => hno ⟨H, hPH, hW, hsc, hr'⟩

end Program

/-! ## The prefix route -/

section Prefix
variable [ModeClass Md]

/-- **A racy SC witness for the labels `L`** under the measure `r` (`WitnessOf`): an SC-consistent
well-formed graph with the labels `L`, racy under `r`; or a last read `m` of its thread, in a thread
no event joins, that `rcv` selects, such that for every label the read may take when it returns `v`
(`Lab.Recv`), an SC-consistent well-formed graph racy under `r` has `L`'s labels but that one at
`m`. -/
abbrev RaceWitnessAt (r : RaceRule Md X V O) (src : Sourceless) (rcv : Lab Md X V O → Prop)
    (L : Eid → Option (Lab Md X V O)) : Prop :=
  WitnessOf (fun H => ¬ H.RaceFreeR r) src rcv L

/-- **The prefix route's property of a model** under the measure `r`: every racy well-formed graph
the model accepts has a closed prefix whose labels have a racy SC witness, giving another value
only to a read `rcv` selects. -/
def PrefixWitness (cons : Graph Md X V O → Prop) (r : RaceRule Md X V O) (src : Sourceless)
    (rcv : Lab Md X V O → Prop) : Prop :=
  ∀ G : Graph Md X V O, G.Wf → cons G → ¬ G.RaceFreeR r →
    ∃ n, G.PorfClosed n ∧ RaceWitnessAt r src rcv (G.restrict n).lab

omit [ModeClass Md] in
/-- **A model and a measure that meet the route's laws have the prefix route's property**
(`PrefixLaws.exists_witness`), the plain accesses as the reads it gives another value. -/
theorem PrefixLaws.prefixWitness {cons : Graph Md X V O → Prop} {r : RaceRule Md X V O}
    {src : Sourceless} {plain : Lab Md X V O → Prop} (law : PrefixLaws cons r src plain) :
    PrefixWitness cons r src plain :=
  fun _ hG hc hr => law.exists_witness hG hc hr

/-- **The prefix route gives the race witness of every program** whose receptive reads include
those the route gives another value: by P1 the prefix's labels are the program's, by P2 so are
they with the read revalued. -/
theorem GraphProg.raceWitness_of_prefix {cons : Graph Md X V O → Prop} {r : RaceRule Md X V O}
    {src : Sourceless} {rcv : Lab Md X V O → Prop} (h : PrefixWitness cons r src rcv)
    (P : GraphProg Md X V O) (hrcv : ∀ l, l.isR = true → rcv l → P.rcv l) :
    P.RaceWitness cons r src := by
  intro G hG hP hc hr
  obtain ⟨n, hn, hw⟩ := h G hG hc hr
  have hPn := P.closed G hG hP n hn
  rcases hw with ⟨H, hl, hW, hsc, hr'⟩ | ⟨m, l, v, hlm, hnone, hlive, hR, hrc, hall⟩
  · exact ⟨H, hl ▸ hPn, hW, hsc, hr'⟩
  · obtain ⟨l', hrecv, hP'⟩ := P.recv _ m l hPn hlm hnone hlive hR (hrcv l hR hrc) v
    obtain ⟨H, hl, hW, hsc, hr'⟩ := hall l' hrecv
    exact ⟨H, hl ▸ hP', hW, hsc, hr'⟩

end Prefix

/-! ## C11's measure: RC11 meets both hypotheses -/

namespace RaceRule.C11

variable [ModeClass Md] {r : RaceRule Md X V O} {rs : RE Md X V O} {src : Sourceless}

/-- **Under a measure of C11's shape, race freedom is the DRF-SC theorems' own**: no data race and
no apart race under RC11's happens-before. -/
theorem raceFreeR_iff (h : r.C11 rs) {G : Graph Md X V O} : G.RaceFreeR r ↔ G.RaceFreeA rs :=
  forall_congr' fun _ => forall_congr' fun _ => not_congr h.raceR_iff

variable [ScLaws Md] [DecidableEq X]

/-- **H1 for RC11 under C11's measure**, among the graphs whose synchronising events are SC
(`sc_of_rc11_raceFreeA`). -/
theorem graphDrfSc (hrs : RsOk rs) (h : r.C11 rs) :
    GraphDrfSc (fun G => (RC11.cat rs).cons src G ∧ G.ScModes) r src :=
  fun _ hG hc hfree => sc_of_rc11_raceFreeA hrs hG hc.1 hc.2 (h.raceFreeR_iff.mp hfree)

/-- **RC11 has the prefix route's property under C11's measure**, giving another value to plain
reads only: it meets the route's laws (`RaceRule.C11.prefixLaws`, `PrefixLaws.prefixWitness`). -/
theorem prefixWitness (hrs : RsOk rs) (h : r.C11 rs) :
    PrefixWitness (fun G => (RC11.cat rs).cons src G ∧ G.ScModes) r src
      (fun l => l.md ModeClass.atomic = false) :=
  (h.prefixLaws hrs).prefixWitness

/-- **H2 for RC11 under C11's measure**, for every program (`GraphProg.raceWitness_of_prefix`). -/
theorem raceWitness (hrs : RsOk rs) (h : r.C11 rs) (P : GraphProg Md X V O) :
    P.RaceWitness (fun G => (RC11.cat rs).cons src G ∧ G.ScModes) r src :=
  GraphProg.raceWitness_of_prefix (prefixWitness hrs h) P P.plain_rcv

end RaceRule.C11

end FVM.Memory.Binding
