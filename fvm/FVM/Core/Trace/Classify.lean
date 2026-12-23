import FVM.Core.IterMorph
import FVM.Core.Iteration.Laws
import FVM.Core.Trace.Step
import FVM.Core.Trace.WP

/-!
# Classifying runs by their value in `T`

Every run is read off its least fixpoint in `T`. When the loop's step has runs without gaps
(every step built from `ret`, `emit` and bind), the run **halts** (`ret`), **diverges silently**
(`div` of a finite list), or **diverges eventfully** (`div` of a stream known everywhere)
(docs: trace layer, "Three kinds of run"). The classification needs one fact about fixpoints: if
the step's runs have no **gap** (an unknown index followed by a known one), neither do the
fixpoint's (`T.GapFree`; docs: trace layer, "Traces without gaps"). `pure`, `bind` and suprema
of chains keep the absence of gaps (`iter_closed`, `FVM.Core.IterMorph`), so every `iter` whose step
has no gap has none (`T.iter_gapFree`), and a run with no gap is one of the three (`T.classify`).

For an event step (`TStep`, `FVM.Core.Trace.Step`), the three kinds are characterised by predicates
on its step sequence (`TStep.classify`; docs: trace layer, "A step sequence and its run"):

* `run s = ret t r ↔ Halts s t r` (`TStep.run_eq_ret_iff`), so two halting step sequences from one
  state end alike (`TStep.halts_unique`);
* `run s = div Str.empty ↔ SilentForever s` (`TStep.run_eq_bot_iff`);
* **silent divergence is divergence with a finite trace** (`TStep.reachesSilentDiv_iff_finite`),
  so its absence is the `wp` with divergence postcondition `DivPost.eventful`
  (`TStep.not_reachesSilentDiv_iff_wp`), proved by a measure
  (`TStep.wp_eventful_of_measure_vc`), not by fixpoint induction (`T.not_adm_wp_eventful`).

Two event steps that agree on a set of states (`TStep.AgreeOn`, `FVM.Core.Trace.Step`) have the same
run from each of its states (`TStep.AgreeOn.run_eq`, by lockstep simulation). A step that agrees
with another except where it stops, with a result of a class `stop`, has the other's run, or takes
the other's steps, with their events, to a state from which its own step stops
(`TStep.run_eq_or_stops`): the trace-level form of a budget (docs: trace layer, "Budgets on the
trace base").

**Credits.** The three kinds of run follow CompCert's program behaviours (`Behaviors.v`), where a
program terminates, diverges after a finite trace, reacts with an infinite one, or goes wrong.
Here a run that ends with an outcome halts, and the kinds are read off one value, the least
fixpoint in `T` (docs: credits, "The trace layer"). The absence of silent divergence of the run as a
weakest precondition, proved with a measure, is FVM's own (docs: credits, "Original to FVM").
-/

open Lean.Order Std.WP

namespace FVM

/-! ## Streams without gaps -/

namespace Str

variable {E : Type}

/-- No gap: once an index is unknown, every later one is. The fixpoint of a step whose runs have
no gap has a trace without gaps (`T.iter_gapFree`): a finite list or a stream known everywhere. -/
def GapFree (s : Str E) : Prop := ∀ n, s n = none → s (n + 1) = none

theorem gapFree_ofList (l : List E) : (ofList l).GapFree := by
  intro n h
  rw [ofList_apply] at h ⊢
  rw [List.getElem?_eq_none_iff] at h ⊢
  omega

theorem GapFree.prepend (l : List E) {s : Str E} (hs : s.GapFree) :
    (Str.prepend l s).GapFree := by
  intro n h
  by_cases hn : n < l.length
  · rw [prepend_apply_of_lt hn, List.getElem?_eq_none_iff] at h; omega
  · rw [prepend_apply_of_le (Nat.le_of_not_lt hn)] at h
    rw [prepend_apply_of_le (by omega), show n + 1 - l.length = n - l.length + 1 by omega]
    exact hs _ h

/-- In a stream without gaps, a known index has every earlier index known. -/
theorem GapFree.known_lt {s : Str E} (hs : s.GapFree) {n m : Nat} (hm : m < n) {x : E}
    (hx : s n = some x) : ∃ y, s m = some y := by
  cases h : s m with
  | some y => exact ⟨y, rfl⟩
  | none =>
    exfalso
    have : ∀ k, s (m + k) = none := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih => exact hs _ ih
    have := this (n - m)
    rw [show m + (n - m) = n by omega, hx] at this
    cases this

/-- `GapFree` is admissible: if the supremum of a chain knew index `n + 1` but not `n`, the
element that knows `n + 1` would know `n`, and so would the supremum. -/
theorem adm_gapFree : admissible (GapFree : Str E → Prop) := by
  intro c hc hall n hn
  cases h : CCPO.csup hc (n + 1) with
  | none => rfl
  | some e =>
    exfalso
    obtain ⟨u, hu, hun⟩ := csup_eq_some hc h
    cases hu' : u n with
    | none => rw [hall u hu n hu'] at hun; cases hun
    | some e' =>
      have := le_iff.mp (le_csup hc hu) n e' hu'
      rw [hn] at this; cases this

/-- A stream with no gap is a finite list followed by nothing, or known everywhere. -/
theorem GapFree.cases {u : Str E} (hu : u.GapFree) : (∃ t, u = ofList t) ∨ (∀ n, u n ≠ none) := by
  by_cases h : ∃ n, u n = none
  · left
    obtain ⟨n, hn⟩ := h
    induction n generalizing u with
    | zero =>
      refine ⟨[], funext fun m => ?_⟩
      induction m with
      | zero => simpa [ofList] using hn
      | succ m ih => simpa [ofList] using hu m ih
    | succ n ih =>
      cases h0 : u 0 with
      | none =>
        have hall : ∀ m, u m = none := fun m => by
          induction m with
          | zero => exact h0
          | succ m ih' => exact hu m ih'
        exact ih hu (hall n)
      | some e =>
        obtain ⟨t, ht⟩ := ih (u := fun m => u (m + 1)) (fun m hm => hu (m + 1) hm) hn
        refine ⟨e :: t, funext fun m => ?_⟩
        cases m with
        | zero => simpa [ofList] using h0
        | succ m => simpa [ofList] using congrFun ht m
  · exact .inr fun n hn => h ⟨n, hn⟩

/-- `prepend p s` is the finite trace `t` only if `t` starts with `p` and `s` is the rest. -/
theorem prepend_eq_ofList : ∀ (p t : List E) (s : Str E),
    Str.prepend p s = ofList t → ∃ t', t = p ++ t' ∧ s = ofList t'
  | [], t, s, h => ⟨t, rfl, h⟩
  | a :: p, [], s, h => by have := congrFun h 0; simp [ofList] at this
  | a :: p, b :: t, s, h => by
    have h0 := congrFun h 0
    simp only [prepend_cons_zero, ofList, Option.some.injEq] at h0
    subst h0
    obtain ⟨t', rfl, rfl⟩ := prepend_eq_ofList p t s (funext fun n => congrFun h (n + 1))
    exact ⟨t', rfl, rfl⟩

end Str

/-! ## Runs without gaps, and the three kinds of run -/

namespace T

variable {E α β : Type}

/-- The trace of a run has no gap. -/
def GapFree (x : T E α) : Prop := x.events.GapFree

theorem gapFree_ret (l : List E) (a : α) : (ret l a).GapFree := Str.gapFree_ofList l

theorem gapFree_pure (a : α) : (pure a : T E α).GapFree := gapFree_ret [] a

theorem GapFree.prepend (l : List E) {x : T E α} (hx : x.GapFree) : (T.prepend l x).GapFree := by
  unfold GapFree; rw [events_prepend]; exact Str.GapFree.prepend l hx

theorem GapFree.bind {x : T E α} {f : α → T E β} (hx : x.GapFree) (hf : ∀ a, (f a).GapFree) :
    (x >>= f).GapFree := by
  cases x with
  | ret l a => exact (hf a).prepend l
  | div s => exact hx

theorem adm_gapFree : admissible (GapFree : T E α → Prop) :=
  adm_of_adm_div _ Str.adm_gapFree

/-- **Fixpoints keep the absence of gaps**: `iter` of a step whose runs have no gap has none. -/
theorem iter_gapFree {S R : Type} (step : S → T E (S ⊕ R)) (h : ∀ s, (step s).GapFree) :
    ∀ s, (iter step s).GapFree :=
  iter_closed (m := T E) GapFree gapFree_pure (fun _ _ hx hf => hx.bind hf) adm_gapFree step h

/-- **The three kinds of run**, for a run with no gap: it halts, diverges silently (a finite
trace), or diverges eventfully (a trace known at every index). -/
theorem classify {x : T E α} (hx : x.GapFree) :
    (∃ l a, x = ret l a) ∨ (∃ l, x = div (Str.ofList l)) ∨ (∃ u, x = div u ∧ ∀ n, u n ≠ none) := by
  cases x with
  | ret l a => exact .inl ⟨l, a, rfl⟩
  | div u =>
    rcases Str.GapFree.cases hx with ⟨t, rfl⟩ | hinf
    · exact .inr (.inl ⟨t, rfl⟩)
    · exact .inr (.inr ⟨u, rfl, hinf⟩)

end T

/-! ## Event steps -/

namespace TStep

variable {E S R : Type} (st : TStep E S R)

/-- The step as a computation in `T`. -/
def toT (s : S) : T E (S ⊕ R) := .ret (st s).1 (st s).2

/-- The run of the event step from a state: the least fixpoint of the step in `T`. -/
def run : S → T E R := iter st.toT

/-! ### Unfolding -/

theorem run_unfold (s : S) : st.run s = T.prepend (st s).1 (kont st.run (st s).2) := by
  rw [run, iter_unfold]; rfl

theorem run_of_step_inl {s s' : S} {es : List E} (h : st s = (es, .inl s')) :
    st.run s = T.prepend es (st.run s') := by
  rw [run_unfold, h]; rfl

theorem run_of_step_inr {s : S} {es : List E} {r : R} (h : st s = (es, .inr r)) :
    st.run s = .ret es r := by
  rw [run_unfold, h]; simp

theorem run_of_star {s s' : S} {t : List E} (h : Star st s t s') :
    st.run s = T.prepend t (st.run s') := by
  induction h with
  | refl => simp
  | next s s₁ s₂ es t hs _ ih => rw [run_of_step_inl st hs, ih, T.prepend_prepend]

theorem run_gapFree (s : S) : (st.run s).GapFree :=
  T.iter_gapFree _ (fun _ => T.gapFree_ret _ _) s

/-! ### Runs that halt -/

theorem run_of_halts {s : S} {t : List E} {r : R} (h : Halts st s t r) : st.run s = .ret t r := by
  induction h with
  | ret s es r hs => exact run_of_step_inr st hs
  | next s s' es t r hs _ ih => rw [run_of_step_inl st hs, ih]; rfl

theorem halts_of_run : ∀ s t r, st.run s = .ret t r → Halts st s t r := by
  refine iter.fixpoint_induct st.toT (fun X => ∀ s t r, X s = .ret t r → Halts st s t r)
    (admissible_pi _ fun s => admissible_pi _ fun t => admissible_pi _ fun r =>
      adm_at s (P := fun x : T E R => x = .ret t r → Halts st s t r)
        (T.adm_of_div _ fun _ h => by cases h)) ?_
  intro X ih s t r h
  change (st.toT s >>= kont X) = _ at h
  simp only [toT, T.ret_bind] at h
  rcases hs : st s with ⟨es, s' | r'⟩ <;> rw [hs] at h <;> dsimp only [kont] at h
  · cases hX : X s' with
    | div _ => rw [hX] at h; cases h
    | ret t' r'' =>
      rw [hX] at h; simp only [T.prepend_ret, T.ret.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .next s s' es t' r'' hs (ih s' t' r'' hX)
  · simp only [T.pure_eq, T.prepend_ret, T.ret.injEq, List.append_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .ret s es r' hs

theorem run_eq_ret_iff (s : S) (t : List E) (r : R) : st.run s = .ret t r ↔ Halts st s t r :=
  ⟨halts_of_run st s t r, run_of_halts st⟩

/-- Two halting step sequences from the same state end with the same result: both are the run. -/
theorem halts_unique {s : S} {t t' : List E} {r r' : R} (h : Halts st s t r)
    (h' : Halts st s t' r') : r = r' := by
  have e := (run_of_halts st h).symm.trans (run_of_halts st h')
  cases e; rfl

/-! ### Two event steps that agree -/

/-- **Two event steps that agree on `P` have the same run** from every state of `P`: lockstep
simulation (`iter_sim`) of `st₁.toT` and `st₂.toT` on the diagonal of `P`. -/
theorem AgreeOn.run_eq {st₁ st₂ : TStep E S R} {P : S → Prop} (h : AgreeOn st₁ st₂ P) {s : S}
    (hs : P s) : st₁.run s = st₂.run s := by
  refine iter_sim (fun a b => a = b ∧ P a) st₁.toT st₂.toT ?_ s s ⟨rfl, hs⟩
  rintro a _ ⟨rfl, ha⟩
  obtain ⟨heq, hcl⟩ := h a ha
  rcases hst : st₁ a with ⟨es, a' | r⟩
  · refine ⟨.ret es (.inl ⟨(a', a'), rfl, hcl es a' hst⟩), ?_, ?_⟩
    · simp only [toT, hst, T.map_ret]; rfl
    · simp only [toT, ← heq, hst, T.map_ret]; rfl
  · refine ⟨.ret es (.inr r), ?_, ?_⟩
    · simp only [toT, hst, T.map_ret]; rfl
    · simp only [toT, ← heq, hst, T.map_ret]; rfl

/-- **A step that agrees with another except where it stops**: if from every state `st₁` takes
`st₂`'s step or leaves with a result of `stop`, then the run of `st₁` is the run of `st₂`, or
`st₁` stopped. In the second case `st₂` reached a state `x` after the events `l`, so its run is `l`
followed by its run from `x`; the run of `st₁` is `l`, then the events `l'` of its own step from
`x`, which left with a result `r` of `stop`. The events `l'` are not compared with `st₂`'s. -/
theorem run_eq_or_stops {st₁ st₂ : TStep E S R} {stop : R → Prop}
    (h : ∀ x, st₁ x = st₂ x ∨ ∃ es r, st₁ x = (es, .inr r) ∧ stop r) (s : S) :
    st₁.run s = st₂.run s ∨
      ∃ l x l' r, Star st₂ s l x ∧ st₁ x = (l', .inr r) ∧ stop r ∧
        st₁.run s = .ret (l ++ l') r ∧ st₂.run s = T.prepend l (st₂.run x) := by
  by_cases hh : ∃ t r, Halts st₁ s t r
  · obtain ⟨t, r, hh⟩ := hh
    induction hh with
    | ret s es r hst =>
      rcases h s with heq | ⟨es', r', hst', hr'⟩
      · left; rw [run_of_step_inr st₁ hst, run_of_step_inr st₂ (heq ▸ hst)]
      · rw [hst] at hst'; cases hst'
        right
        exact ⟨[], s, es, r, .refl s, hst, hr', by rw [run_of_step_inr st₁ hst]; rfl, by simp⟩
    | next s s' es t r hst _ ih =>
      have hst₂ : st₂ s = (es, .inl s') := by
        rcases h s with heq | ⟨es', r', hst', _⟩
        · exact heq ▸ hst
        · rw [hst] at hst'; cases hst'
      rw [run_of_step_inl st₁ hst, run_of_step_inl st₂ hst₂]
      rcases ih with heq | ⟨l, x, l', r', hs, hx, hr', h₁, h₂⟩
      · left; rw [heq]
      · right
        refine ⟨es ++ l, x, l', r', .next _ _ _ _ _ hst₂ hs, hx, hr', ?_, ?_⟩
        · rw [h₁, T.prepend_ret, List.append_assoc]
        · rw [h₂, T.prepend_prepend]
  · left
    refine AgreeOn.run_eq (P := fun x => ¬ ∃ t r, Halts st₁ x t r) (fun x hx => ⟨?_, ?_⟩) hh
    · rcases h x with heq | ⟨es, r, hst, _⟩
      · exact heq
      · exact absurd ⟨es, r, .ret x es r hst⟩ hx
    · rintro es x' hst ⟨t, r, ht⟩
      exact hx ⟨es ++ t, r, .next x x' es t r hst ht⟩

/-! ### Silent forever from the start is the bottom -/

theorem run_le_bot_of_silentForever : ∀ s, SilentForever st s → st.run s ⊑ .div Str.empty := by
  refine iter.fixpoint_induct st.toT (fun X => ∀ s, SilentForever st s → X s ⊑ .div Str.empty)
    (admissible_pi _ fun s =>
      adm_at s (P := fun x : T E R => SilentForever st s → x ⊑ .div Str.empty)
        fun c hc h hs => csup_le hc fun y hy => h y hy hs) ?_
  intro X ih s hs
  cases hs with
  | next s s' hst hs' =>
    change (st.toT s >>= kont X) ⊑ _
    simp only [toT, hst, T.ret_bind, T.prepend_nil]
    exact ih s' hs'

theorem silentForever_of_run_eq_bot (s : S) (h : st.run s = .div Str.empty) :
    SilentForever st s := by
  refine SilentForever.coinduct st (fun s => st.run s = .div Str.empty) ?_ s h
  intro s hs
  rw [run_unfold] at hs
  rcases hst : st s with ⟨es, s' | r⟩ <;> rw [hst] at hs
  · cases es with
    | nil => exact ⟨s', rfl, by simpa [kont] using hs⟩
    | cons e es =>
      exfalso
      cases hk : kont st.run (Sum.inl s' : S ⊕ R) with
      | ret l a => rw [hk] at hs; simp at hs
      | div u =>
        rw [hk] at hs; simp only [T.prepend_div, T.div.injEq] at hs
        have := congrFun hs 0; simp at this
  · simp at hs

theorem run_eq_bot_iff (s : S) : st.run s = .div Str.empty ↔ SilentForever st s :=
  ⟨silentForever_of_run_eq_bot st s, fun h =>
    PartialOrder.rel_antisymm (run_le_bot_of_silentForever st s h) (T.bot_le _)⟩

/-! ### Silent divergence is divergence with a finite trace -/

/-- An event of the fixpoint's trace is emitted within a finite prefix of the step sequence. -/
theorem emitsIndex_of_events : ∀ s n e, (st.run s).events n = some e → EmitsIndex st s n := by
  refine iter.fixpoint_induct st.toT (fun X => ∀ s n e, (X s).events n = some e → EmitsIndex st s n)
    ?_ ?_
  · refine admissible_pi _ fun s => admissible_pi _ fun n => admissible_pi _ fun e =>
      adm_at s (P := fun x : T E R => x.events n = some e → EmitsIndex st s n) ?_
    refine T.adm_of_adm_div _ fun c hc hall h => ?_
    obtain ⟨u, hu, hun⟩ := Str.csup_eq_some hc h
    exact hall u hu hun
  · intro X ih s n e h
    change (st.toT s >>= kont X).events n = some e at h
    simp only [toT, T.ret_bind, T.events_prepend] at h
    rcases hst : st s with ⟨es, x⟩
    rw [hst] at h
    by_cases hn : n < es.length
    · exact ⟨[], s, .refl s, es, x, hst, by simpa using hn⟩
    · rw [Str.prepend_apply_of_le (Nat.le_of_not_lt hn)] at h
      rcases x with s' | r
      · obtain ⟨t, s'', hstar, es', x', hst', hlt⟩ := ih s' _ _ h
        refine ⟨es ++ t, s'', .next s s' s'' es t hst hstar, es', x', hst', ?_⟩
        simp only [List.length_append]; omega
      · simp [kont, Str.ofList] at h

theorem run_div_of_reachesSilentDiv {s : S} (h : ReachesSilentDiv st s) :
    ∃ t, st.run s = .div (Str.ofList t) := by
  obtain ⟨t, s', hstar, hsil⟩ := h
  exact ⟨t, by rw [run_of_star st hstar, (run_eq_bot_iff st s').mpr hsil]; rfl⟩

theorem reachesSilentDiv_of_run_div {t : List E} {s : S} (h : st.run s = .div (Str.ofList t)) :
    ReachesSilentDiv st s := by
  suffices main : ∀ (n : Nat) (t : List E) (s : S), t.length = n →
      st.run s = .div (Str.ofList t) → ReachesSilentDiv st s from main _ t s rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro t s hn h
  cases t with
  | nil => exact ⟨[], s, .refl s, silentForever_of_run_eq_bot st s h⟩
  | cons e t' =>
    have h0 : (st.run s).events 0 = some e := by rw [h]; simp [Str.ofList]
    obtain ⟨u, s₁, hstar, es, x, hst, hlt⟩ := emitsIndex_of_events st s 0 e h0
    have hrun := run_of_star st hstar
    rw [run_unfold st s₁, hst] at hrun
    rcases x with s₂ | r <;> dsimp only [kont] at hrun
    · -- the run gets past the first event: recurse on the strictly shorter remaining trace
      rw [h, T.prepend_prepend] at hrun
      cases hX : st.run s₂ with
      | ret l a => rw [hX] at hrun; simp at hrun
      | div v =>
        rw [hX] at hrun; simp only [T.prepend_div, T.div.injEq] at hrun
        obtain ⟨t₃, ht, hv⟩ := Str.prepend_eq_ofList (u ++ es) (e :: t') v hrun.symm
        have hlen : t₃.length < n := by
          have := congrArg List.length ht
          simp only [List.length_append, List.length_cons] at this hn
          omega
        obtain ⟨t₄, s₄, hstar₄, hsil⟩ := ihn _ hlen t₃ s₂ rfl (by rw [hX, hv])
        exact ⟨u ++ es ++ t₄, s₄, (hstar.trans (Star.single hst)).trans hstar₄, hsil⟩
    · rw [h] at hrun; simp at hrun

/-- **Silent divergence is divergence with a finite trace**, read off the least fixpoint; the
right side has no coinduction in it. -/
theorem reachesSilentDiv_iff_finite (s : S) :
    ReachesSilentDiv st s ↔ ∃ t, st.run s = .div (Str.ofList t) :=
  ⟨run_div_of_reachesSilentDiv st, fun ⟨_, h⟩ => reachesSilentDiv_of_run_div st h⟩

/-- **Every run, read off its least fixpoint**: it halts with its finite trace; or it diverges
silently (with a finite trace); or it diverges eventfully (with a trace known at every index). -/
theorem classify (s : S) :
    (∃ t r, st.run s = .ret t r ∧ Halts st s t r) ∨
    (∃ t, st.run s = .div (Str.ofList t) ∧ ReachesSilentDiv st s) ∨
    (∃ u, st.run s = .div u ∧ (∀ n, u n ≠ none) ∧ ¬ ReachesSilentDiv st s) := by
  rcases T.classify (run_gapFree st s) with ⟨t, r, h⟩ | ⟨t, h⟩ | ⟨u, h, hinf⟩
  · exact .inl ⟨t, r, h, (run_eq_ret_iff st s t r).mp h⟩
  · exact .inr (.inl ⟨t, h, (reachesSilentDiv_iff_finite st s).mpr ⟨t, h⟩⟩)
  · refine .inr (.inr ⟨u, h, hinf, fun hsd => ?_⟩)
    obtain ⟨t, ht⟩ := (reachesSilentDiv_iff_finite st s).mp hsd
    rw [h] at ht; cases ht
    exact DivPost.not_eventful_ofList t hinf

/-! ### Eventful divergence as a divergence postcondition, and the measure rule -/

/-- The absence of silent divergence is the `wp` of the run, from any history, with divergence
postcondition `DivPost.eventful`, which fixpoint induction does not prove
(`T.not_adm_wp_eventful`). -/
theorem not_reachesSilentDiv_iff_wp (s : S) (h : List E) :
    ¬ ReachesSilentDiv st s ↔ wp (st.run s) (fun _ _ => True) DivPost.eventful h := by
  rcases classify st s with ⟨t, r, hr, _⟩ | ⟨t, hr, hsd⟩ | ⟨u, hr, hinf, hno⟩
  · rw [hr]; simp only [T.wp_ret, iff_true]
    intro hsd
    obtain ⟨t', h'⟩ := run_div_of_reachesSilentDiv st hsd; rw [hr] at h'; cases h'
  · rw [hr, T.wp_div, DivPost.eventful_prepend]
    exact ⟨fun hn => absurd hsd hn, fun hall => absurd hall (DivPost.not_eventful_ofList t)⟩
  · rw [hr, T.wp_div, DivPost.eventful_prepend]; exact ⟨fun _ => hinf, fun _ => hno⟩

/-- **The measure rule, as a `wp`**: if the run diverges, every index of its trace is known
(`DivPost.eventful`). -/
theorem wp_eventful_of_measure (Inv : S → Prop) (μ : S → Nat)
    (hinv : ∀ s s' es, Inv s → st s = (es, .inl s') → Inv s')
    (hdec : ∀ s s', Inv s → st s = ([], .inl s') → μ s' < μ s)
    (s : S) (hs : Inv s) (h : List E) : wp (st.run s) (fun _ _ => True) DivPost.eventful h :=
  (not_reachesSilentDiv_iff_wp st s h).mp (not_reachesSilentDiv_of_measure st Inv μ hinv hdec s hs)

/-- The postcondition of one step in the measure rule: the step keeps `Inv`, and if it emitted
nothing (from the empty history) the measure decreases. Named after the conclusion it yields,
`DivPost.eventful` (`wp_eventful_of_measure_vc`); it asks for no event. -/
def EventfulPost (Inv : S → Prop) (μ : S → Nat) (s : S) : S ⊕ R → List E → Prop
  | .inl s', h' => Inv s' ∧ (h' = [] → μ s' < μ s)
  | .inr _, _ => True

/-- The measure rule with its premise as one triple per step, which `vcgen` reduces to one
verification condition once `TStep.toT` is unfolded (`vcgen [TStep.toT]`, through `T.ret_spec`):
the step keeps `Inv`, and a step that emits nothing decreases the measure. A step
that emits may raise the measure, so a run that never ends but keeps emitting passes. -/
theorem wp_eventful_of_measure_vc (Inv : S → Prop) (μ : S → Nat)
    (hvc : ∀ s, Inv s → Triple (st.toT s) (fun h => h = []) (EventfulPost Inv μ s) DivPost.total)
    (s : S) (hs : Inv s) (h : List E) : wp (st.run s) (fun _ _ => True) DivPost.eventful h := by
  have step : ∀ s, Inv s → EventfulPost Inv μ s (st s).2 (st s).1 := fun s hi => by
    simpa [toT] using (hvc s hi).le_wp [] rfl
  refine wp_eventful_of_measure st Inv μ (fun s s' es hi hst => ?_) (fun s s' hi hst => ?_) s hs h
  · have := step s hi; rw [hst] at this; exact this.1
  · have := step s hi; rw [hst] at this; exact this.2 rfl

end TStep

end FVM
