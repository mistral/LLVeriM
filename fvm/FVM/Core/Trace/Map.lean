import FVM.Core.IterMorph
import FVM.Core.Trace.Classify

/-!
# Mapping and filtering the events of a run

Two operations on the event type of the trace base.

**Mapping every event.** `T.mapEv f` maps every event of a run in the trace base and keeps its
shape: a run that halted stays halted, with the mapped list and the same value, and a `div` stays a
`div`, with the mapped stream (`Str.map`; docs: bases, "Events and the trace base"). It is an
`IterMorph` (a monad morphism with `T.mapEv f x ⊑ y` admissible, `T.mapEv_iterMorph`;
docs: base layer, "Changing the monad under a loop"), so it commutes with `iter`: the run of a loop
whose events are renamed or tagged is the run of the loop, mapped. A run put together from the
runs of several parts can so tag each event with the part that emitted it.

**Filtering.** `Str.filterMap f` keeps the events of a stream that `f` maps to `some`, and maps
them (docs: trace layer, "FVM.Core.Trace.Map"). On a partial stream it cannot be read index by
index: the `k`-th event of the image depends on how many earlier events pass, which is known only
once every earlier index is. So `Str.filterMap f s` is the limit of the images of the known prefixes
of `s` (`Str.take?`): index `k` is known iff some known prefix has an image with a `k`-th element
(`Str.filterMap_apply`). It is
* monotone (`Str.filterMap_mono`) and continuous: it preserves the suprema of chains
  (`Str.filterMap_csup`);
* without gaps, whatever `s` (`Str.filterMap_gapFree`);
* the map `Str.map g` on a stream without gaps all of whose events pass, with `f e = some (g e)`
  (`Str.filterMap_of_total`; on a stream with a gap the map keeps what follows the gap, the filter
  stops at it), the empty stream if none passes (`Str.filterMap_of_none`), and the list's
  `filterMap` on a finite trace (`Str.filterMap_ofList`).
-/

open Lean.Order

namespace FVM

namespace Str

variable {E F : Type}

/-- Every event of a stream mapped by `f`; an index not yet produced stays unknown. -/
def map (f : E → F) (s : Str E) : Str F := fun n => (s n).map f

@[simp] theorem map_apply (f : E → F) (s : Str E) (n : Nat) : s.map f n = (s n).map f := rfl

theorem map_prepend (f : E → F) (l : List E) (s : Str E) :
    (prepend l s).map f = prepend (l.map f) (s.map f) := by
  induction l with
  | nil => rfl
  | cons e l ih => funext n; cases n with
    | zero => rfl
    | succ n => exact congrFun ih n

end Str

namespace T

variable {E F α : Type}

/-- Every event of a run mapped by `f`: the value of a run that halted, or the divergence of one
that did not, is kept. -/
def mapEv (f : E → F) : T E α → T F α
  | .ret l a => .ret (l.map f) a
  | .div s => .div (s.map f)

theorem mapEv_prepend (f : E → F) (l : List E) (x : T E α) :
    mapEv f (prepend l x) = prepend (l.map f) (mapEv f x) := by
  cases x with
  | ret l' a => simp [mapEv]
  | div s => simp [mapEv, Str.map_prepend]

/-- **The event map commutes with `iter`**: it is a monad morphism, and `mapEv f x ⊑ y` is
admissible in `x`, since a known index of the image comes from a known index of an element of the
chain. -/
theorem mapEv_iterMorph (f : E → F) : IterMorph (m := T E) (n := T F) (fun _ => mapEv f) where
  map_pure _ := rfl
  map_bind x g := by
    cases x with
    | ret l a => exact mapEv_prepend f l (g a)
    | div s => rfl
  adm y := adm_of_adm_div _ fun c hc hall => by
    show (div ((CCPO.csup hc).map f) : T F _) ⊑ y
    rw [div_le_iff, Str.le_iff]
    intro n e he
    simp only [Str.map_apply, Option.map_eq_some_iff] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨s, hs, hsn⟩ := Str.csup_eq_some hc he'
    exact Str.le_iff.mp (div_le_iff.mp (hall s hs)) n (f e') (by simp [hsn])

end T

namespace Str

variable {E F : Type}

/-! ## Known prefixes -/

/-- The first `n` events of a stream, if all of them are known. -/
def take? (s : Str E) : Nat → Option (List E)
  | 0 => some []
  | n + 1 => match take? s n, s n with
    | some l, some e => some (l ++ [e])
    | _, _ => none

theorem take?_succ {s : Str E} {n : Nat} {l : List E} :
    take? s (n + 1) = some l ↔ ∃ l₀ e, take? s n = some l₀ ∧ s n = some e ∧ l = l₀ ++ [e] := by
  simp only [take?]
  constructor
  · intro h
    split at h
    · next l₀ e h₁ h₂ => cases h; exact ⟨l₀, e, h₁, h₂, rfl⟩
    · cases h
  · rintro ⟨l₀, e, h₁, h₂, rfl⟩
    rw [h₁, h₂]

theorem take?_length : ∀ {s : Str E} {n : Nat} {l : List E}, take? s n = some l → l.length = n
  | _, 0, l, h => by cases h; rfl
  | s, n + 1, l, h => by
    obtain ⟨l₀, e, h₁, _, rfl⟩ := take?_succ.mp h
    simp [take?_length h₁]

theorem take?_get : ∀ {s : Str E} {n : Nat} {l : List E}, take? s n = some l →
    ∀ i, i < n → l[i]? = s i
  | _, 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s, n + 1, l, h, i, hi => by
    obtain ⟨l₀, e, h₁, h₂, rfl⟩ := take?_succ.mp h
    have hl := take?_length h₁
    by_cases hin : i < n
    · rw [List.getElem?_append_left (by omega)]; exact take?_get h₁ i hin
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, h₂]; rfl

theorem take?_of_known : ∀ {s : Str E} {n : Nat}, (∀ i, i < n → ∃ e, s i = some e) →
    ∃ l, take? s n = some l
  | _, 0, _ => ⟨[], rfl⟩
  | s, n + 1, h => by
    obtain ⟨l₀, h₀⟩ := take?_of_known (s := s) (n := n) fun i hi => h i (by omega)
    obtain ⟨e, he⟩ := h n (by omega)
    exact ⟨l₀ ++ [e], take?_succ.mpr ⟨l₀, e, h₀, he, rfl⟩⟩

theorem take?_add {s : Str E} {n : Nat} : ∀ {k : Nat} {l' : List E}, take? s (n + k) = some l' →
    ∃ l r, take? s n = some l ∧ l' = l ++ r
  | 0, l', h => ⟨l', [], h, by simp⟩
  | k + 1, l', h => by
    obtain ⟨l₀, e, h₁, _, rfl⟩ := (take?_succ (n := n + k)).mp h
    obtain ⟨l, r, hl, rfl⟩ := take?_add h₁
    exact ⟨l, r ++ [e], hl, by simp⟩

theorem take?_le {s s' : Str E} (h : s ⊑ s') : ∀ {n : Nat} {l : List E},
    take? s n = some l → take? s' n = some l
  | 0, _, hl => hl
  | n + 1, l, hl => by
    obtain ⟨l₀, e, h₁, h₂, rfl⟩ := take?_succ.mp hl
    exact take?_succ.mpr ⟨l₀, e, take?_le h h₁, le_iff.mp h n e h₂, rfl⟩

/-- A known prefix of a chain's supremum is a known prefix of one element of the chain. -/
theorem take?_csup {c : Str E → Prop} (hc : chain c) (hne : ∃ s, c s) :
    ∀ {n : Nat} {l : List E}, take? (CCPO.csup hc) n = some l → ∃ s, c s ∧ take? s n = some l
  | 0, l, h => by obtain ⟨s, hs⟩ := hne; exact ⟨s, hs, h⟩
  | n + 1, l, h => by
    obtain ⟨l₀, e, h₁, h₂, rfl⟩ := take?_succ.mp h
    obtain ⟨s₁, hs₁, ht₁⟩ := take?_csup hc hne h₁
    obtain ⟨s₂, hs₂, ht₂⟩ := csup_eq_some hc h₂
    rcases hc s₁ s₂ hs₁ hs₂ with h12 | h21
    · exact ⟨s₂, hs₂, take?_succ.mpr ⟨l₀, e, take?_le h12 ht₁, ht₂, rfl⟩⟩
    · exact ⟨s₁, hs₁, take?_succ.mpr ⟨l₀, e, ht₁, le_iff.mp h21 n e ht₂, rfl⟩⟩

theorem mem_take? {s : Str E} {n : Nat} {l : List E} (hl : take? s n = some l) {x : E}
    (hx : x ∈ l) : ∃ i, s i = some x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, by rw [← take?_get hl i (by rw [← take?_length hl]; exact hi)]; simp⟩

theorem take?_ofList_prefix {l l' : List E} {n : Nat} (h : take? (ofList l) n = some l') :
    ∃ r, l = l' ++ r := by
  have hlen := take?_length h
  have hget : ∀ i, i < n → l'[i]? = l[i]? := fun i hi => by
    rw [take?_get h i hi, ofList_apply]
  have hn : n ≤ l.length := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have := hget l.length hlt
    rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem (by omega)] at this
    cases this
  refine ⟨l.drop n, ?_⟩
  have : l' = l.take n := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [hget i hi, List.getElem?_take_of_lt hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [this, List.take_append_drop]

theorem take?_ofList_full (l : List E) : take? (ofList l) l.length = some l := by
  obtain ⟨l', hl'⟩ := take?_of_known (s := ofList l) (n := l.length) fun i hi =>
    ⟨l[i], by rw [ofList_apply, List.getElem?_eq_getElem hi]⟩
  obtain ⟨r, hr⟩ := take?_ofList_prefix hl'
  have h1 := take?_length hl'
  have : r = [] := by
    have := congrArg List.length hr
    simp only [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst this
  rw [hl', hr, List.append_nil]

/-! ## Filtering -/

/-- The images under `f` of the known prefixes of `s`. -/
def prefixImages (f : E → Option F) (s : Str E) : Str F → Prop :=
  fun u => ∃ n l, take? s n = some l ∧ u = ofList (l.filterMap f)

theorem chain_prefixImages (f : E → Option F) (s : Str E) : chain (prefixImages f s) := by
  have key : ∀ n k l l', take? s n = some l → take? s (n + k) = some l' →
      ofList (l.filterMap f) ⊑ ofList (l'.filterMap f) := by
    intro n k l l' h h'
    obtain ⟨l₁, r, h₁, rfl⟩ := take?_add h'
    rw [h] at h₁; cases h₁
    rw [List.filterMap_append]
    show ofList _ ⊑ prepend (l.filterMap f ++ r.filterMap f) empty
    rw [← prepend_append]; exact ofList_le_prepend _ _
  rintro _ _ ⟨n, l, h, rfl⟩ ⟨n', l', h', rfl⟩
  by_cases hn : n ≤ n'
  · left; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact key n k l l' h h'
  · right; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn)
    exact key n' k l' l h' h

/-- **The image of a partial stream** under a partial map: the limit of the images of its known
prefixes. -/
noncomputable def filterMap (f : E → Option F) (s : Str E) : Str F :=
  CCPO.csup (chain_prefixImages f s)

/-- Index `k` of the image is known iff some known prefix has an image with a `k`-th event. -/
theorem filterMap_apply {f : E → Option F} {s : Str E} {k : Nat} {x : F} :
    filterMap f s k = some x ↔ ∃ n l, take? s n = some l ∧ (l.filterMap f)[k]? = some x := by
  constructor
  · intro h
    obtain ⟨u, ⟨n, l, hl, rfl⟩, hu⟩ := csup_eq_some (chain_prefixImages f s) h
    rw [ofList_apply] at hu
    exact ⟨n, l, hl, hu⟩
  · rintro ⟨n, l, hl, hx⟩
    have := le_csup (chain_prefixImages f s) ⟨n, l, hl, rfl⟩
    exact le_iff.mp this k x (by rw [ofList_apply]; exact hx)

theorem filterMap_mono (f : E → Option F) {s s' : Str E} (h : s ⊑ s') :
    filterMap f s ⊑ filterMap f s' := by
  rw [le_iff]
  intro k x hx
  obtain ⟨n, l, hl, hx⟩ := filterMap_apply.mp hx
  exact filterMap_apply.mpr ⟨n, l, take?_le h hl, hx⟩

theorem chain_filterMap (f : E → Option F) {c : Str E → Prop} (hc : chain c) :
    chain (fun u => ∃ s, c s ∧ u = filterMap f s) := by
  rintro _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
  rcases hc s s' hs hs' with h | h
  · exact .inl (filterMap_mono f h)
  · exact .inr (filterMap_mono f h)

/-- **Continuity:** the image of a chain's supremum is the supremum of the images. -/
theorem filterMap_csup (f : E → Option F) {c : Str E → Prop} (hc : chain c) :
    filterMap f (CCPO.csup hc) = CCPO.csup (chain_filterMap f hc) := by
  apply PartialOrder.rel_antisymm
  · rw [le_iff]
    intro k x hx
    obtain ⟨n, l, hl, hx'⟩ := filterMap_apply.mp hx
    have hlen : 0 < l.length := by
      have := (List.getElem?_eq_some_iff.mp hx').1
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le k) this)
        (List.length_filterMap_le f l)
    have hn : 0 < n := by rw [← take?_length hl]; exact hlen
    have h0 : ∃ e, CCPO.csup hc 0 = some e := by
      rw [← take?_get hl 0 hn]; exact ⟨_, (List.getElem?_eq_getElem hlen)⟩
    obtain ⟨e, he⟩ := h0
    obtain ⟨s₀, hs₀, _⟩ := csup_eq_some hc he
    obtain ⟨s, hs, hts⟩ := take?_csup hc ⟨s₀, hs₀⟩ hl
    have : filterMap f s k = some x := filterMap_apply.mpr ⟨n, l, hts, hx'⟩
    exact le_iff.mp (le_csup (chain_filterMap f hc) ⟨s, hs, rfl⟩) k x this
  · apply csup_le
    rintro _ ⟨s, hs, rfl⟩
    exact filterMap_mono f (le_csup hc hs)

/-- An image has no gap, whatever the stream. -/
theorem filterMap_gapFree (f : E → Option F) (s : Str E) : (filterMap f s).GapFree := by
  intro k hk
  cases h : filterMap f s (k + 1) with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨n, l, hl, hx⟩ := filterMap_apply.mp h
    have hlt : k < (l.filterMap f).length := by
      have := (List.getElem?_eq_some_iff.mp hx).1; omega
    have : filterMap f s k = some (l.filterMap f)[k] :=
      filterMap_apply.mpr ⟨n, l, hl, List.getElem?_eq_getElem hlt⟩
    rw [hk] at this; cases this

private theorem filterMap_eq_map_of {f : E → Option F} {g : E → F} :
    ∀ {l : List E}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    have ha : f a = some (g a) := h a (by simp)
    have ih := filterMap_eq_map_of (l := l) fun x hx => h x (by simp [hx])
    simp [ha, ih]

/-- **On a stream without gaps whose events all pass**, the image is the stream mapped. -/
theorem filterMap_of_total {f : E → Option F} {g : E → F} {s : Str E}
    (hs : s.GapFree) (h : ∀ n e, s n = some e → f e = some (g e)) :
    filterMap f s = s.map g := by
  have hfm : ∀ n l, take? s n = some l → l.filterMap f = l.map g := by
    intro n l hl
    apply filterMap_eq_map_of
    intro x hx
    obtain ⟨i, hi⟩ := mem_take? hl hx
    exact h i x hi
  funext k
  rw [map_apply]
  cases hk : s k with
  | some e =>
    show filterMap f s k = some (g e)
    obtain ⟨l, hl⟩ := take?_of_known (s := s) (n := k + 1) fun i hi => by
      by_cases hik : i < k
      · exact hs.known_lt hik hk
      · have : i = k := by omega
        subst this; exact ⟨e, hk⟩
    apply filterMap_apply.mpr
    refine ⟨k + 1, l, hl, ?_⟩
    rw [hfm _ _ hl, List.getElem?_map, take?_get hl k (Nat.lt_succ_self k), hk]
    rfl
  | none =>
    show filterMap f s k = none
    cases h' : filterMap f s k with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨n, l, hl, hx⟩ := filterMap_apply.mp h'
      rw [hfm _ _ hl, List.getElem?_map] at hx
      have hlen := take?_length hl
      cases hlk : l[k]? with
      | none => rw [hlk] at hx; cases hx
      | some y =>
        have hkn : k < n := by have := (List.getElem?_eq_some_iff.mp hlk).1; omega
        rw [take?_get hl k hkn, hk] at hlk; cases hlk

/-- A stream none of whose events passes has the empty image. -/
theorem filterMap_of_none {f : E → Option F} {s : Str E} (h : ∀ n e, s n = some e → f e = none) :
    filterMap f s = empty := by
  funext k
  cases h' : filterMap f s k with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨n, l, hl, hx⟩ := filterMap_apply.mp h'
    rw [List.filterMap_eq_nil_iff.mpr fun y hy =>
      (by obtain ⟨i, hi⟩ := mem_take? hl hy; exact h i y hi)] at hx
    cases hx

/-- On a finite trace, the image is the list's. -/
theorem filterMap_ofList (f : E → Option F) (l : List E) :
    filterMap f (ofList l) = ofList (l.filterMap f) := by
  funext k
  apply Option.ext
  intro x
  rw [filterMap_apply, ofList_apply]
  constructor
  · rintro ⟨n, l', hl', hx⟩
    obtain ⟨r, rfl⟩ := take?_ofList_prefix hl'
    rw [List.filterMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  · intro hx
    exact ⟨l.length, l, take?_ofList_full l, hx⟩

end Str

end FVM
