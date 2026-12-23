/-!
# Histories and infinite sequences of indices

Two predicates of the trace base that read no run and no monad (docs: bases, "FVM.Core.Trace.Hist"):

* `SafeHist G h`: every event of a history `h` meets the event predicate `G` at its index, the
  form in which a divergence postcondition asks the same of a run that halted (`FVM.Core.Trace.WP`);
* `InfOften P` and `EvAlways P` (infinitely often, eventually always): the two properties of the
  indices of an infinite sequence, such as the steps of a run that never ends, that conditions on
  infinite runs (fairness, progress) are stated with.

A module of its own, with no import, so that the trace base and the higher layers share them
without the event steps.
-/

namespace FVM

/-! ## Histories that meet an event predicate -/

/-- Every event of the history `h` meets the event predicate `G` at its index. -/
def SafeHist {E : Type} (G : Nat → E → Prop) (h : List E) : Prop := ∀ n e, h[n]? = some e → G n e

namespace SafeHist

variable {E : Type} {G : Nat → E → Prop}

@[simp] theorem nil : SafeHist G [] := fun _ _ h => by simp at h

@[simp] theorem append_singleton (h : List E) (e : E) :
    SafeHist G (h ++ [e]) ↔ SafeHist G h ∧ G h.length e := by
  constructor
  · intro hs
    refine ⟨fun n e' he => hs n e' ?_, hs h.length e (by simp)⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]; exact he
  · rintro ⟨hs, he⟩ n e' hn
    rw [List.getElem?_append] at hn
    split at hn
    · exact hs n e' hn
    · next hlt =>
      rw [List.getElem?_singleton] at hn
      split at hn
      · next h0 => cases hn; rwa [show n = h.length by omega]
      · cases hn

/-- `SafeHist` of a history built with `::`: its first event at index `0`, then the rest with
indices shifted by one. -/
@[simp] theorem cons (e : E) (h : List E) :
    SafeHist G (e :: h) ↔ G 0 e ∧ SafeHist (fun n => G (n + 1)) h := by
  constructor
  · intro hs
    exact ⟨hs 0 e rfl, fun n e' he => hs (n + 1) e' (by simpa using he)⟩
  · rintro ⟨he, hs⟩ n e' hn
    cases n with
    | zero => cases hn; exact he
    | succ n => exact hs n e' (by simpa using hn)

end SafeHist

/-! ## Infinitely often and eventually always -/

/-- `P` holds at arbitrarily late indices: after every index, at some later one. -/
def InfOften (P : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ P m

/-- `P` holds at every index from some index on. -/
def EvAlways (P : Nat → Prop) : Prop := ∃ n, ∀ m, n ≤ m → P m

theorem InfOften.mono {P Q : Nat → Prop} (h : ∀ m, P m → Q m) (hP : InfOften P) : InfOften Q :=
  fun n => let ⟨m, hm, hp⟩ := hP n; ⟨m, hm, h m hp⟩

theorem EvAlways.mono {P Q : Nat → Prop} (h : ∀ m, P m → Q m) (hP : EvAlways P) : EvAlways Q :=
  let ⟨n, hn⟩ := hP; ⟨n, fun m hm => h m (hn m hm)⟩

theorem EvAlways.infOften {P : Nat → Prop} (h : EvAlways P) : InfOften P :=
  fun n => let ⟨k, hk⟩ := h; ⟨n + k, by omega, hk _ (by omega)⟩

/-- Not infinitely often is eventually never. -/
theorem not_infOften {P : Nat → Prop} : ¬ InfOften P ↔ EvAlways (fun m => ¬ P m) := by
  constructor
  · intro h
    refine Classical.byContradiction fun h' => h fun n => ?_
    exact Classical.byContradiction fun hn => h' ⟨n, fun m hm hp => hn ⟨m, hm, hp⟩⟩
  · rintro ⟨n, hn⟩ h
    obtain ⟨m, hm, hp⟩ := h n
    exact hn m hm hp

end FVM
