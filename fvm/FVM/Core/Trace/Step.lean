/-!
# Event steps and their step sequences

An *event step* `TStep E S R` is a step function with no monad: from a state it emits a finite
list of events, then continues in a new state or leaves with a result. It is total and
deterministic by its type. A step is *silent* when it emits no event. With primitives that never
diverge (`FrameSem.PrimsNoDiv`), the machine over the trace base is the run of an event step,
`SemT.machineStep` (`SemT.runM_run_eq`, `FVM.Core.Trace.Adequacy`). An event step is read here
through its *step sequences* from a state (docs: trace layer, "Event steps"):

* finite (`Star`) and halting (`Halts`);
* infinite, events allowed (`Diverges`), and silent forever (`SilentForever`);
* *silent divergence* (`ReachesSilentDiv`): the step sequence reaches a state from which it is
  silent forever, so it never ends and emits finitely many events. A measure that decreases on every
  silent step rules it out (`not_reachesSilentDiv_of_measure`;
  docs: trace layer, "The measure rule for silent steps").

Two event steps *agree* on a set of states (`AgreeOn`) when they take the same step from each of
them and their steps that continue stay in it. A step sequence of one from a state of the set is
then one of the other (`AgreeOn.star`, `AgreeOn.halts`), and so is the run
(`TStep.AgreeOn.run_eq`, `FVM.Core.Trace.Classify`).

No definition or theorem here mentions the trace base `T` or any monad: a language that builds an
event step gets these definitions and theorems from event lists alone. Their reading in `T` (the
run of an event step, its least fixpoint in `T`, `TStep.run`, and the three kinds of run) is
`FVM.Core.Trace.Classify`. Silent divergence of one activation, on the same steps, is
`FVM.Core.Trace.StepActivation`.

**Credits.** `SilentForever` and `Diverges` follow the step predicates of CompCert's `Smallstep.v`:
FVM's `Diverges` is CompCert's `forever`, and CompCert's behaviour `Diverges` is FVM's
`ReachesSilentDiv` (docs: credits, "The trace layer").
-/

namespace FVM

/-! ## Event steps -/

/-- An event step: a total, deterministic step that emits a finite list of events, then continues
in a new state or leaves with a result. With primitives that never diverge
(`FrameSem.PrimsNoDiv`), the machine over the trace base is the run of one, `SemT.machineStep`
(`SemT.runM_run_eq`). -/
abbrev TStep (E S R : Type) := S → List E × (S ⊕ R)

namespace TStep

variable {E S R : Type} (st : TStep E S R)

/-- Finite step sequences, with the events they emit. -/
inductive Star : S → List E → S → Prop where
  /-- No step: the empty sequence. -/
  | refl (s : S) : Star s [] s
  /-- A step that continues, then a finite sequence from the new state. -/
  | next (s s' s'' : S) (es t : List E) :
      st s = (es, .inl s') → Star s' t s'' → Star s (es ++ t) s''

/-- Step sequences that halt. -/
inductive Halts : S → List E → R → Prop where
  /-- A step that leaves with a result. -/
  | ret (s : S) (es : List E) (r : R) : st s = (es, .inr r) → Halts s es r
  /-- A step that continues, then a sequence that halts from the new state. -/
  | next (s s' : S) (es t : List E) (r : R) :
      st s = (es, .inl s') → Halts s' t r → Halts s (es ++ t) r

/-- An infinite sequence of steps that emit nothing. -/
coinductive SilentForever : S → Prop where
  | next (s s' : S) : st s = ([], .inl s') → SilentForever s' → SilentForever s

/-- **Silent divergence** from `s`: the step sequence from `s` reaches a state from which it is
silent forever. Its per-activation form is `ActSilentDiv` (`FVM.Core.Trace.StepActivation`). -/
def ReachesSilentDiv (s : S) : Prop := ∃ t s', Star st s t s' ∧ SilentForever st s'

theorem Star.trans {st : TStep E S R} {s s' s'' : S} {t t' : List E} (h : Star st s t s')
    (h' : Star st s' t' s'') : Star st s (t ++ t') s'' := by
  induction h with
  | refl => exact h'
  | next s s₁ s₂ es t hs _ ih => rw [List.append_assoc]; exact .next _ _ _ _ _ hs (ih h')

theorem Star.single {st : TStep E S R} {s s' : S} {es : List E} (h : st s = (es, .inl s')) :
    Star st s es s' := by
  simpa using Star.next s s' s' es [] h (.refl s')

/-- A finite step sequence to `s'`, then a step from `s'` that leaves, is a step sequence that
halts. -/
theorem halts_of_star {st : TStep E S R} {s s' : S} {t es : List E} {r : R} (hs : Star st s t s')
    (hst : st s' = (es, .inr r)) : Halts st s (t ++ es) r := by
  induction hs with
  | refl => simpa using Halts.ret _ _ _ hst
  | next s s₁ s₂ es' t hst' _ ih => rw [List.append_assoc]; exact .next _ _ _ _ _ hst' (ih hst)

/-! ## Two event steps that agree -/

/-- **`st₁` and `st₂` agree on `P`**: from every state of `P` they take the same step, and a step
that continues from a state of `P` reaches a state of `P`. Every step sequence of one from a state
of `P` is then one of the other (`AgreeOn.star`, `AgreeOn.halts`), and so is its run
(`TStep.AgreeOn.run_eq`, `FVM.Core.Trace.Classify`). -/
def AgreeOn (st₁ st₂ : TStep E S R) (P : S → Prop) : Prop :=
  ∀ x, P x → st₁ x = st₂ x ∧ ∀ es x', st₁ x = (es, .inl x') → P x'

section AgreeOn

variable {st₁ st₂ : TStep E S R} {P : S → Prop}

theorem AgreeOn.symm (h : AgreeOn st₁ st₂ P) : AgreeOn st₂ st₁ P := fun x hx =>
  ⟨(h x hx).1.symm, fun es x' hs => (h x hx).2 es x' ((h x hx).1.trans hs)⟩

theorem AgreeOn.next (h : AgreeOn st₁ st₂ P) {x x' : S} {es : List E} (hx : P x)
    (hs : st₁ x = (es, .inl x')) : st₂ x = (es, .inl x') ∧ P x' :=
  ⟨(h x hx).1 ▸ hs, (h x hx).2 es x' hs⟩

/-- A finite step sequence of `st₁` from a state of `P` is one of `st₂`, and ends in `P`. -/
theorem AgreeOn.star (h : AgreeOn st₁ st₂ P) {x y : S} {t : List E} (hs : Star st₁ x t y)
    (hx : P x) : Star st₂ x t y ∧ P y := by
  induction hs with
  | refl => exact ⟨.refl _, hx⟩
  | next x x' y es t hst _ ih =>
    obtain ⟨hst', hx'⟩ := h.next hx hst
    obtain ⟨hs', hy⟩ := ih hx'
    exact ⟨.next _ _ _ _ _ hst' hs', hy⟩

/-- A step sequence of `st₁` that halts from a state of `P` is one of `st₂`. -/
theorem AgreeOn.halts (h : AgreeOn st₁ st₂ P) {x : S} {t : List E} {r : R}
    (hs : Halts st₁ x t r) (hx : P x) : Halts st₂ x t r := by
  induction hs with
  | ret x es r hst => exact .ret _ _ _ ((h x hx).1 ▸ hst)
  | next x x' es t r hst _ ih =>
    obtain ⟨hst', hx'⟩ := h.next hx hst
    exact .next _ _ _ _ _ hst' (ih hx')

end AgreeOn

/-! ## Finite prefixes and the measure rule -/

/-- The event at index `n` is emitted within a finite prefix of the step sequence. -/
def EmitsIndex (s : S) (n : Nat) : Prop :=
  ∃ t s', Star st s t s' ∧ ∃ es x, st s' = (es, x) ∧ n < t.length + es.length

/-- **The measure rule**: an invariant kept by every step and a measure that decreases on every
silent step rule out silent divergence. A step that emits may raise the measure. -/
theorem not_reachesSilentDiv_of_measure (Inv : S → Prop) (μ : S → Nat)
    (hinv : ∀ s s' es, Inv s → st s = (es, .inl s') → Inv s')
    (hdec : ∀ s s', Inv s → st s = ([], .inl s') → μ s' < μ s)
    (s : S) (hs : Inv s) : ¬ ReachesSilentDiv st s := by
  have noSil : ∀ n s, μ s = n → Inv s → ¬ SilentForever st s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hμ hi hsil
      cases hsil with
      | next s s' hst hsil' =>
        exact ih (μ s') (hμ ▸ hdec s s' hi hst) s' rfl (hinv s s' [] hi hst) hsil'
  have reach : ∀ {s t s'}, Star st s t s' → Inv s → Inv s' := by
    intro s t s' h
    induction h with
    | refl => exact id
    | next s s₁ s₂ es t hst _ ih => exact fun hi => ih (hinv s s₁ es hi hst)
  rintro ⟨t, s', hstar, hsil⟩
  exact noSil _ s' rfl (reach hstar hs) hsil

/-! ## Divergence is an infinite step sequence -/

/-- An infinite step sequence (events allowed). -/
coinductive Diverges : S → Prop where
  | next (s s' : S) (es : List E) : st s = (es, .inl s') → Diverges s' → Diverges s

/-- The step is a function, so a step sequence that halts does not diverge. -/
theorem not_diverges_of_halts {s : S} {t : List E} {r : R} (h : Halts st s t r) : ¬ Diverges st s := by
  induction h with
  | ret s es r hs => intro hd; cases hd with | next _ s' es' hs' _ => rw [hs] at hs'; cases hs'
  | next s s' es t r hs _ ih =>
    intro hd; cases hd with
    | next _ s'' es' hs' hd' => rw [hs] at hs'; cases hs'; exact ih hd'

/-- A step sequence that never halts diverges, since the step is total. -/
theorem diverges_of_not_halts {s : S} (h : ¬ ∃ t r, Halts st s t r) : Diverges st s := by
  refine Diverges.coinduct st (fun s => ¬ ∃ t r, Halts st s t r) ?_ s h
  intro s hs
  rcases hst : st s with ⟨es, s' | r⟩
  · exact ⟨s', es, rfl, fun ⟨t, r, ht⟩ => hs ⟨es ++ t, r, .next s s' es t r hst ht⟩⟩
  · exact absurd ⟨es, r, .ret s es r hst⟩ hs

end TStep

end FVM
