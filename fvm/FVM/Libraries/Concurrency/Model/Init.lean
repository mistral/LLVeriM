import FVM.Libraries.Concurrency.Model.SC

/-!
# Initial values, and SC over memories that start at them

Under `Sourceless.anyValue` a read with no source write is allowed and its value is the language's
(`Model.Cat`). `Graph.InitVal init` fixes it: such a read returns the initial value of its
location. `SplitModel.withInit` adds it to the step-checked part of a split model; it survives
closed prefixes (`InitVal.restrict`), so a truncation-exact model stays one (`TruncExact.withInit`).
`SC.splitInit init` is SC over memories whose locations start at `init`.

This is the second of the two conventions for the initial state (docs: graphs and models, "The
initial state"): initial values with no initialising writes, the one a language whose sequential
memory starts every location at a value uses. The first, an initialising thread `0` that writes the
initial values before it spawns any thread, so that its writes come before the events of every
thread it spawns, is what a model that reads the initialisation as ordinary writes needs;
`Graph.InitFirst` is a stronger form, in which every event of thread `0` comes first.
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-! ## Sourceless reads read the initial value -/

/-- Every read with no source write returns the initial value `init` of its location. -/
def Graph.InitVal (init : X → V) (G : Graph Md X V O) : Prop :=
  ∀ r x v, G.rf r = none → G.loc? r = some x → (G.lab r).bind Lab.rval? = some v → v = init x

theorem Graph.InitVal.restrict {init : X → V} {G : Graph Md X V O} (h : G.InitVal init)
    (n : Nat → Nat) : (G.restrict n).InitVal init := by
  intro r x v hrf hloc hv
  rw [Graph.rf_restrict] at hrf
  rw [Graph.loc?_restrict] at hloc
  rw [Graph.lab_restrict] at hv
  by_cases hk : r.idx < n r.tid
  · simp only [hk, ↓reduceIte] at hrf hloc hv
    exact h r x v hrf hloc hv
  · simp [hk] at hv

/-- **A split model whose sourceless reads return the initial value** of their location. -/
def SplitModel.withInit (s : SplitModel Md X V O) (init : X → V) : SplitModel Md X V O where
  pre G := s.pre G ∧ G.InitVal init
  fin := s.fin
  hb := s.hb
  pre_restrict G n hw hn h := ⟨s.pre_restrict G n hw hn h.1, h.2.restrict n⟩

/-- Initial values keep truncation-exactness. -/
theorem SplitModel.TruncExact.withInit {s : SplitModel Md X V O} (h : s.TruncExact)
    (init : X → V) : (s.withInit init).TruncExact where
  porf := ⟨fun G hw hc => h.porf.porfc G hw hc.1⟩
  fin_restrict := h.fin_restrict

namespace SC

/-- **SC over memories that start at `init`**: sourceless reads allowed, returning the initial
value. -/
abbrev splitInit (init : X → V) : SplitModel Md X V O := (split .anyValue).withInit init

theorem truncExact_init (init : X → V) : (splitInit init : SplitModel Md X V O).TruncExact :=
  (truncExact .anyValue).withInit init

theorem ord_den {G : Graph Md X V O} {a b : Eid} :
    (ord : RE Md X V O).den G a b ↔
      G.po a b ∨ G.rfE a b ∨ G.co a b ∨ G.fr a b ∨ G.frNone a b := by
  show Rel.union (po.den G) _ a b ↔ _
  rw [den_po]; exact Iff.rfl

theorem atomicity_den {G : Graph Md X V O} {a b : Eid} :
    (atomicity : RE Md X V O).den G a b ↔ ∃ l, G.lab a = some l ∧ l.isU = true ∧
      ∃ c, (G.fr a c ∨ G.frNone a c) ∧ G.co c b := by
  constructor
  · rintro ⟨a', ⟨la, lb, hla, hlb, h⟩, c, hc, hcb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hU⟩ := h
    exact ⟨la, hla, hU, c, hc, hcb⟩
  · rintro ⟨l, hl, hU, c, hc, hcb⟩
    exact ⟨a, ⟨l, l, hl, hl, by simp [hU]⟩, c, hc, hcb⟩

theorem cons_split_iff {init : X → V} {G : Graph Md X V O} :
    (splitInit init : SplitModel Md X V O).pre G ↔
      G.ValOk ∧ Acyclic ((ord : RE Md X V O).den G) ∧
        Irrefl ((atomicity : RE Md X V O).den G) ∧ (Cat.causalAx : Ax Md X V O).holds G ∧
          G.InitVal init := by
  constructor
  · rintro ⟨⟨hv, _, hax⟩, hi⟩
    exact ⟨hv, hax (.acyclic ord) (by simp [cat, ord]), hax (.irrefl atomicity) (by simp [cat]),
      hax Cat.causalAx (by simp [cat]), hi⟩
  · rintro ⟨hv, ha, hu, hc, hi⟩
    refine ⟨⟨hv, trivial, fun ax hax => ?_⟩, hi⟩
    simp only [cat, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl
    · exact ha
    · exact hu
    · exact hc

/-- A graph SC-consistent with every read sourced is consistent under initial values. -/
theorem pre_of_forbidden {init : X → V} {G : Graph Md X V O}
    (h : (cat : Cat Md X V O).cons .forbidden G) :
    (splitInit init : SplitModel Md X V O).pre G := by
  refine ⟨⟨h.1, trivial, h.2.2⟩, fun r x v hrf _ hv => ?_⟩
  exfalso
  have hR : G.isR r := by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => rw [hl] at hv; exact ⟨l, hl, by cases l <;> simp_all [Lab.rval?, Lab.isR]⟩
  have := h.2.1 r hR
  rw [hrf] at this; cases this

end SC

/-- **A graph a cat model accepts with every read sourced is accepted under initial values**: no
read is sourceless, so the initial values constrain nothing. -/
theorem Cat.preInit_of_forbidden {init : X → V} {c : Cat Md X V O} {G : Graph Md X V O}
    (h : c.cons .forbidden G) : ((SplitModel.ofCat .anyValue c trueFin).withInit init).pre G := by
  refine ⟨⟨h.1, trivial, h.2.2⟩, fun r x v hrf _ hv => ?_⟩
  exfalso
  have hR : G.isR r := by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => rw [hl] at hv; exact ⟨l, hl, by cases l <;> simp_all [Lab.rval?, Lab.isR]⟩
  have := h.2.1 r hR
  rw [hrf] at this; cases this

end FVM.Concurrency
