import Equiv.Whole.StartLink
import Equiv.Sim.DivOut

/-!
# `ObsSame` for diverging runs and output limits (top level)

**Status: proved below.** No
`sorry`.

`StartLink.startLinkCore_stmt` concludes `ObsSame (ObsL (runLinked m lm file o)) (ObsL (runL m f args o'))`.
`ObsSame` (StartLink.lean:147-151) on two diverging runs asks for the same in-scope status and the
same output limit (`Out.SameLimit`, Obs.lean:135). Neither the linked run nor `runL` is the other
step for step:
* the linked run's start function runs first (a prologue: a fixed number of steps, **no
  events**, so `l = []`; the statements also allow any *silent* event list `l`, `Silent`);
* R's simulation may stutter (different step counts on the two sides), and LLVM2Lean's streams may
  have gaps (`L.streamPrefix` skips unknown indices, Obs.lean:466-477).

This file states the step-free comparisons the top level consumes. Each one is a fact about streams
and `T` trees only: no `Module`, no R.
* `obsSame_div_of_sameEvents_stmt`: two streams with the same known-event prefixes (`SameEvents`)
  have `ObsSame` divergence chains. This holds out of scope too: the error index is matched as well.
* `sameEvents_of_cofinal_stmt`: list-prefix cofinality in both directions (any timing, any gaps)
  gives `SameEvents`. This is the shape R's lock-step produces.
* `obsSame_div_prepend_silent_stmt` / `obsSame_ObsL_prepend_silent_stmt`: a silent prefix `l`
  (`T.prepend l`, T.lean:161) changes nothing that `ObsL` shows, in both `.fin` and `.div`.
* `obsSame_div_shift_stmt`: **the shifted Out position**. The chain read from stream index `N` on
  (`fun k => streamOut s (k + N)`) has the same limit as the whole chain, provided the stream is
  still in scope at `N`. `shift_needs_scope_stmt` shows the premise is needed (rule 6): a stream
  that writes and then goes out of scope before `N` reaches its output only before `N`.
* `obsSame_of_sameRun_stmt`: the T-level interface for R's final lemmas (`SameRun`: both halt
  with the same trace and the same `Except Outcome Ret`, or both diverge with `SameEvents`).
* `ObsSame` is an equivalence (`obsSame_refl/symm/trans_stmt`), so these chain at the top level:
  `ObsL (runLinked …)` ~ (prologue, silent) ~ R's run ~ `ObsL (runL …)`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkObsDiv
set_option autoImplicit false

open Equiv.Whole.StartLink (ObsSame)

/-! ## Definitions -/

/-- **The same known events**: each finite prefix of known events (`L.streamPrefix`, gaps skipped)
of either stream is one of the other's. -/
def SameEvents (s s' : Str Event) : Prop :=
  (∀ k, ∃ k', L.streamPrefix s' k' = L.streamPrefix s k) ∧
  (∀ k', ∃ k, L.streamPrefix s k = L.streamPrefix s' k')

/-- **A silent event list**: no output and no out-of-scope event (`.sideeffect`s, and writes of no
bytes to descriptor 1 or 2). -/
def Silent (l : List Event) : Prop := L.events l = ({}, none)

/-- **The same run, as `ObsL` reads it** (R's final lemmas' target): both halt with the same trace
and the same result (the final states may differ), or both diverge with the same known events. -/
def SameRun (t t' : T Event (Except Outcome Ret × St)) : Prop :=
  (∃ l a a', t = .ret l a ∧ t' = .ret l a' ∧ a.1 = a'.1) ∨
  (∃ s s', t = .div s ∧ t' = .div s' ∧ SameEvents s s')

/-! ## `ObsSame` is an equivalence -/

def obsSame_refl_stmt : Prop := ∀ {V : Type} (x : Obs V), ObsSame x x
def obsSame_symm_stmt : Prop := ∀ {V : Type} (x y : Obs V), ObsSame x y → ObsSame y x
def obsSame_trans_stmt : Prop :=
  ∀ {V : Type} (x y z : Obs V), ObsSame x y → ObsSame y z → ObsSame x z

/-! ## Diverging runs -/

/-- **Same known events, same divergence observation** (in scope or not). -/
def obsSame_div_of_sameEvents_stmt : Prop :=
  ∀ {V : Type} (s s' : Str Event), SameEvents s s' →
    ObsSame (V := V) (.div (L.streamOut s)) (.div (L.streamOut s'))

/-- **Cofinal known-event prefixes give `SameEvents`** (any step timing, any gaps): known-event
prefixes grow by at most one event per index, so a prefix of a later prefix is met exactly. -/
def sameEvents_of_cofinal_stmt : Prop :=
  ∀ s s' : Str Event,
    (∀ k, ∃ k', L.streamPrefix s k <+: L.streamPrefix s' k') →
    (∀ k', ∃ k, L.streamPrefix s' k' <+: L.streamPrefix s k) →
    SameEvents s s'

/-- **A silent prefix**: the stream after a silent `l` (`Str.prepend`, T.lean:61) has the
divergence observation of the stream itself. -/
def obsSame_div_prepend_silent_stmt : Prop :=
  ∀ {V : Type} (l : List Event) (s : Str Event), Silent l →
    ObsSame (V := V) (.div (L.streamOut (Str.prepend l s))) (.div (L.streamOut s))

/-- **The shifted Out position**: from stream index `N` on, the chain has the whole chain's
observation, if the stream is still in scope at `N`. -/
def obsSame_div_shift_stmt : Prop :=
  ∀ {V : Type} (s : Str Event) (N : Nat), (∃ o, L.streamOut s N = .ok o) →
    ObsSame (V := V) (.div (fun k => L.streamOut s (k + N))) (.div (L.streamOut s))

/-- **Rule 6: the scope premise of `obsSame_div_shift_stmt` is needed** (a stream that writes a
byte and then reads stdin, at `N = 2`). -/
def shift_needs_scope_stmt : Prop :=
  ¬ ∀ (s : Str Event) (N : Nat),
    ObsSame (V := Val) (.div (fun k => L.streamOut s (k + N))) (.div (L.streamOut s))

/-! ## `T` trees -/

/-- **A silent prefix of a run** (`T.prepend`, e.g. a prologue with `l = []`, or a bind
after a silent setup) changes nothing that `ObsL` shows. -/
def obsSame_ObsL_prepend_silent_stmt : Prop :=
  ∀ (l : List Event) (t : T Event (Except Outcome Ret × St)), Silent l →
    ObsSame (ObsL (T.prepend l t)) (ObsL t)

/-- **The interface for R**: `SameRun` runs have the same observation. -/
def obsSame_of_sameRun_stmt : Prop :=
  ∀ t t' : T Event (Except Outcome Ret × St), SameRun t t' → ObsSame (ObsL t) (ObsL t')

/-! # Proofs -/

/-! ## Generic: chains with the same values -/

/-- Two chains that take the same values (each value of one is a value of the other) have the
same divergence observation. -/
theorem obsSame_div_of_sameValues {V : Type} {c c' : Nat → Except Scope Out}
    (h₁ : ∀ k, ∃ k', c' k' = c k) (h₂ : ∀ k', ∃ k, c k = c' k') :
    ObsSame (V := V) (.div c) (.div c') := by
  refine ⟨⟨fun h k' => ?_, fun h k => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := h₂ k'; rw [← hk]; exact h k
  · obtain ⟨k', hk⟩ := h₁ k; rw [← hk]; exact h k'
  · rintro ⟨k, o, hk, hb⟩
    obtain ⟨k', hk'⟩ := h₁ k
    exact ⟨k', o, hk'.trans hk, hb⟩
  · rintro ⟨k', o, hk, hb⟩
    obtain ⟨k, hk'⟩ := h₂ k'
    exact ⟨k, o, hk'.trans hk, hb⟩

theorem obsSame_refl : obsSame_refl_stmt := by
  intro V x
  cases x with
  | fin o e => exact ⟨rfl, rfl⟩
  | div c => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

theorem obsSame_symm : obsSame_symm_stmt := by
  intro V x y h
  cases x <;> cases y
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨h.1.symm, h.2.symm⟩

theorem obsSame_trans : obsSame_trans_stmt := by
  intro V x y z h h'
  cases x <;> cases y <;> cases z
  all_goals first
    | exact h.elim | exact h'.elim
    | exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
    | exact ⟨h.1.trans h'.1, Out.SameLimit.trans h.2 h'.2⟩

/-! ## Streams -/

theorem streamOut_zero (s : Str Event) : L.streamOut s 0 = .ok {} := rfl

/-- `streamOut` reads only the known-event prefix. -/
theorem streamOut_eq_of_prefix {s s' : Str Event} {k k' : Nat}
    (h : L.streamPrefix s k = L.streamPrefix s' k') : L.streamOut s k = L.streamOut s' k' := by
  unfold L.streamOut; rw [h]

theorem obsSame_div_of_sameEvents : obsSame_div_of_sameEvents_stmt := by
  intro V s s' h
  refine obsSame_div_of_sameValues (fun k => ?_) (fun k' => ?_)
  · obtain ⟨k', hk⟩ := h.1 k; exact ⟨k', streamOut_eq_of_prefix hk⟩
  · obtain ⟨k, hk⟩ := h.2 k'; exact ⟨k, streamOut_eq_of_prefix hk⟩

/-- Every list prefix of a known-event prefix is itself a known-event prefix (they grow by at
most one event per index). -/
theorem streamPrefix_of_prefix (s : Str Event) :
    ∀ (k : Nat) (p : List Event), p <+: L.streamPrefix s k → ∃ j, L.streamPrefix s j = p := by
  intro k
  induction k with
  | zero =>
    intro p hp
    exact ⟨0, (List.prefix_nil.mp hp).symm⟩
  | succ k ih =>
    intro p hp
    cases hsk : s k with
    | none =>
      have : L.streamPrefix s (k + 1) = L.streamPrefix s k := by
        simp [L.streamPrefix, hsk]
      exact ih p (this ▸ hp)
    | some e =>
      have he : L.streamPrefix s (k + 1) = L.streamPrefix s k ++ [e] := by
        simp [L.streamPrefix, hsk]
      rw [he, List.prefix_concat_iff] at hp
      rcases hp with hp | hp
      · exact ⟨k + 1, he.trans hp.symm⟩
      · exact ih p hp

theorem sameEvents_of_cofinal : sameEvents_of_cofinal_stmt := by
  intro s s' h₁ h₂
  refine ⟨fun k => ?_, fun k' => ?_⟩
  · obtain ⟨k', hk⟩ := h₁ k
    exact streamPrefix_of_prefix s' k' _ hk
  · obtain ⟨k, hk⟩ := h₂ k'
    exact streamPrefix_of_prefix s k _ hk

/-! ## Silent prefixes -/

theorem streamPrefix_prepend_lt (l : List Event) (s : Str Event) (n : Nat) (hn : n ≤ l.length) :
    L.streamPrefix (Str.prepend l s) n = l.take n := by
  induction n with
  | zero => simp [L.streamPrefix]
  | succ n ihn =>
    have hlt : n < l.length := hn
    rw [L.streamPrefix, ihn (Nat.le_of_lt hlt), Str.prepend_apply_of_lt hlt, List.take_add_one]
    cases l[n]? <;> rfl

theorem streamPrefix_prepend_ge (l : List Event) (s : Str Event) (j : Nat) :
    L.streamPrefix (Str.prepend l s) (j + l.length) = l ++ L.streamPrefix s j := by
  induction j with
  | zero =>
    rw [Nat.zero_add, streamPrefix_prepend_lt l s _ (Nat.le_refl _), List.take_length]
    exact (List.append_nil l).symm
  | succ j ih =>
    rw [show j + 1 + l.length = (j + l.length) + 1 by omega, L.streamPrefix, ih,
      Str.prepend_apply_of_le (by omega), show j + l.length - l.length = j by omega,
      L.streamPrefix, List.append_assoc]

theorem events_silent_append {l : List Event} (hl : Silent l) (l' : List Event) :
    L.events (l ++ l') = L.events l' := by
  rw [L.events_append, hl]
  simp only [Out.nil_append]

theorem silent_take {l : List Event} (hl : Silent l) (n : Nat) : Silent (l.take n) := by
  have h := hl
  unfold Silent at h
  rw [← List.take_append_drop n l, L.events_append] at h
  unfold Silent
  cases he : L.events (l.take n) with
  | mk o sc =>
    rw [he] at h
    cases sc with
    | some x => simp at h
    | none =>
      simp only at h
      have h1 := congrArg (fun p => (Prod.fst p).out) h
      have h2 := congrArg (fun p => (Prod.fst p).err) h
      simp only [Out.append_out, Out.append_err] at h1 h2
      have e1 : o.out = [] := List.append_eq_nil_iff.mp h1 |>.1
      have e2 : o.err = [] := List.append_eq_nil_iff.mp h2 |>.1
      cases o; simp_all

theorem obsSame_div_prepend_silent : obsSame_div_prepend_silent_stmt := by
  intro V l s hl
  refine obsSame_div_of_sameValues (fun k => ?_) (fun j => ⟨j + l.length, ?_⟩)
  · by_cases hk : l.length ≤ k
    · refine ⟨k - l.length, ?_⟩
      unfold L.streamOut
      rw [show k = (k - l.length) + l.length by omega, streamPrefix_prepend_ge,
        events_silent_append hl, Nat.add_sub_cancel]
    · refine ⟨0, ?_⟩
      unfold L.streamOut
      rw [streamPrefix_prepend_lt l s k (by omega), silent_take hl]
      rfl
  · unfold L.streamOut
    rw [streamPrefix_prepend_ge, events_silent_append hl]

/-! ## The shifted Out position -/

theorem streamOut_ok_of_le {s : Str Event} {j N : Nat} (h : j ≤ N) {o : Out}
    (hN : L.streamOut s N = .ok o) : ∃ o', L.streamOut s j = .ok o' := by
  obtain ⟨l, hl⟩ := L.streamPrefix_mono s h
  unfold L.streamOut at hN ⊢
  rw [hl, L.events_append] at hN
  cases he : L.events (L.streamPrefix s j) with
  | mk o' sc =>
    cases sc with
    | some x => rw [he] at hN; cases hN
    | none => exact ⟨o', rfl⟩

theorem obsSame_div_shift : obsSame_div_shift_stmt := by
  intro V s N ⟨oN, hN⟩
  refine ⟨⟨fun h k => ?_, fun h k => h (k + N)⟩, fun b => ⟨?_, ?_⟩⟩
  · by_cases hk : N ≤ k
    · obtain ⟨o, ho⟩ := h (k - N)
      have ho' : L.streamOut s (k - N + N) = .ok o := ho
      rw [Nat.sub_add_cancel hk] at ho'; exact ⟨o, ho'⟩
    · exact streamOut_ok_of_le (by omega) hN
  · rintro ⟨k, o, hk, hb⟩; exact ⟨k + N, o, hk, hb⟩
  · rintro ⟨j, o, hj, hb⟩
    by_cases hjN : N ≤ j
    · exact ⟨j - N, o, show L.streamOut s (j - N + N) = _ by rw [Nat.sub_add_cancel hjN]; exact hj, hb⟩
    · exact ⟨0, oN, by simpa using hN, hb.trans (L.streamOut_mono s (by omega) hj hN)⟩

/-- The rule-6 stream: write one byte to stdout, then read stdin. -/
def outThenIn : Str Event := Str.ofList [.out 1 [1], .inp 0 []]

theorem shift_needs_scope : shift_needs_scope_stmt := by
  intro h
  have hlim := (h outThenIn 2).2 { out := [1] }
  have hr : Out.Reached (L.streamOut outThenIn) { out := [1] } :=
    ⟨1, { out := [1] }, by decide, Out.Prefix.refl _⟩
  obtain ⟨k, o, hk0, -⟩ := hlim.mpr hr
  have hk : L.streamOut outThenIn (k + 2) = .ok o := hk0
  obtain ⟨l, hl⟩ := L.streamPrefix_mono outThenIn (Nat.le_add_left 2 k)
  unfold L.streamOut at hk
  rw [hl, L.events_append] at hk
  have h2 : L.events (L.streamPrefix outThenIn 2) = ({ out := [1] }, some (.lInput 0)) := by decide
  rw [h2] at hk
  cases hk

/-! ## `T` trees -/

theorem obsSame_ObsL_prepend_silent : obsSame_ObsL_prepend_silent_stmt := by
  intro l t hl
  cases t with
  | ret l' a =>
    obtain ⟨r, st⟩ := a
    show ObsSame (ObsL (.ret (l ++ l') (r, st))) (ObsL (.ret l' (r, st)))
    simp only [ObsL, events_silent_append hl]
    exact obsSame_refl _
  | div s =>
    show ObsSame (ObsL (.div (Str.prepend l s))) (ObsL (.div s))
    exact obsSame_div_prepend_silent l s hl

theorem obsSame_of_sameRun : obsSame_of_sameRun_stmt := by
  rintro t t' (⟨l, ⟨r, st⟩, ⟨r', st'⟩, rfl, rfl, hr⟩ | ⟨s, s', rfl, rfl, hs⟩)
  · cases hr
    unfold ObsL
    exact obsSame_refl _
  · exact obsSame_div_of_sameEvents s s' hs

end Equiv.Whole.StartLinkObsDiv
