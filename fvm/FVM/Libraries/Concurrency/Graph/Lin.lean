import FVM.Libraries.Concurrency.Graph.Construct

/-!
# Linearizations: every acyclic relation on a graph's events has one

`topo_sort`: a finite list of events and an acyclic relation give a duplicate-free list of the
same events in an order extending the relation (repeatedly removing a maximal element).
`exists_lin`: for a relation between events of `G`, a linearization `G.IsLin r l` exists iff the
relation is acyclic (the converse is `IsLin.acyclic`). With `r := G.porf`, a linearization is an
interleaving of the graph's threads that respects program order (spawn and join included) and
reads-from: the order in which a run could produce the graph. That some run of a language does
produce the graph in that order is not shown here: it is the exactness of the run order (docs:
graphs and models, "Closed prefixes and the construction").
-/

namespace FVM.Concurrency
open Graph
variable {Md X V O : Type}

theorem before_append {l m : List Eid} {a b : Eid} (h : Before l a b) : Before (l ++ m) a b := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  exact ⟨i, j, hij, by rw [List.getElem?_append_left (by omega)]; exact hi,
    by rw [List.getElem?_append_left hjl]; exact hj⟩

theorem before_snoc {l : List Eid} {a e : Eid} (h : a ∈ l) : Before (l ++ [e]) a e := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  have hil : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨i, l.length, hil, by rw [List.getElem?_append_left hil]; exact hi,
    List.getElem?_concat_length⟩

theorem before_asymm {l : List Eid} (hl : l.Nodup) {a b : Eid} (h1 : Before l a b)
    (h2 : Before l b a) : False := by
  obtain ⟨i, j, hij, hi, hj⟩ := h1
  obtain ⟨i', j', hij', hi', hj'⟩ := h2
  have hil : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  have e1 : i = j' := (hl.getElem?_inj hil).mp (hi.trans hj'.symm)
  have e2 : j = i' := (hl.getElem?_inj hjl).mp (hj.trans hi'.symm)
  omega

theorem before_irrefl {l : List Eid} (hl : l.Nodup) {a : Eid} (h : Before l a a) : False :=
  before_asymm hl h h

/-- A linearization makes its relation acyclic. -/
theorem Graph.IsLin.acyclic {G : Graph Md X V O} {r : Rel} {l : List Eid} (h : G.IsLin r l) :
    Acyclic r := by
  have : ∀ a b, Relation.TransGen r a b → Before l a b := by
    intro a b hab
    induction hab with
    | single h1 => exact h.ext _ _ h1
    | tail _ h2 ih =>
      obtain ⟨i, j, hij, hi, hj⟩ := ih
      obtain ⟨i', j', hij', hi', hj'⟩ := h.ext _ _ h2
      have hjl : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
      have := (h.nodup.getElem?_inj hjl).mp (hj.trans hi'.symm)
      exact ⟨i, j', by omega, hi, hj'⟩
  exact fun a ha => before_irrefl h.nodup (this a a ha)

theorem topo_sort (r : Rel) (hac : Acyclic r) : ∀ (k : Nat) (S : List Eid), S.length ≤ k →
    ∃ l : List Eid, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      ∀ a b, a ∈ S → b ∈ S → r a b → Before l a b := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact ⟨[], .nil, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    cases S with
    | nil => exact ⟨[], .nil, by simp, by simp⟩
    | cons a S0 =>
      classical
      have hrS : Acyclic fun x y => r x y ∧ y ∈ a :: S0 := Acyclic.mono (fun _ _ h => h.1) hac
      obtain ⟨e, he, hmax⟩ := exists_maximal _ (a :: S0) (fun _ _ h => h.2) hrS a (by simp)
      let S' := (a :: S0).filter fun x => decide (x ≠ e)
      have hlen : S'.length < (a :: S0).length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨e, he, by simp⟩
      have hmem' : ∀ x, x ∈ S' ↔ x ∈ a :: S0 ∧ x ≠ e := by simp [S']
      obtain ⟨l', hnd, hmem, hord⟩ := ih S' (by omega)
      refine ⟨l' ++ [e], ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy; subst hy
        exact ((hmem' x).mp ((hmem x).mp hx)).2
      · intro x
        simp only [List.mem_append, List.mem_singleton, hmem, hmem']
        constructor
        · rintro (⟨h, _⟩ | rfl)
          · exact h
          · exact he
        · intro h; by_cases hx : x = e
          · exact .inr hx
          · exact .inl ⟨h, hx⟩
      · intro x y hx hy hxy
        by_cases hye : y = e
        · subst hye
          have hxe : x ≠ y := by rintro rfl; exact hac x (.single hxy)
          exact before_snoc ((hmem x).mpr ((hmem' x).mpr ⟨hx, hxe⟩))
        · have hxe : x ≠ e := by rintro rfl; exact hmax y ⟨hxy, hy⟩
          exact before_append (hord x y ((hmem' x).mpr ⟨hx, hxe⟩) ((hmem' y).mpr ⟨hy, hye⟩) hxy)

/-- An acyclic relation between events of `G` has a linearization. -/
theorem exists_lin (G : Graph Md X V O) (r : Rel) (hac : Acyclic r)
    (hdom : ∀ a b, r a b → G.mem a ∧ G.mem b) : ∃ l, G.IsLin r l := by
  obtain ⟨l, hnd, hmem, hord⟩ := topo_sort r hac _ G.events (Nat.le_refl _)
  refine ⟨l, hnd, fun e => (hmem e).trans (mem_events e), fun a b h => ?_⟩
  exact hord a b ((mem_events a).mpr (hdom a b h).1) ((mem_events b).mpr (hdom a b h).2) h

end FVM.Concurrency
