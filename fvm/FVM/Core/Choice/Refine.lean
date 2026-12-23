import FVM.Core.Effects.Monad
import FVM.Core.Effects.Oracle
import FVM.Core.Effects.TimeTravel
import FVM.Core.Choice.Decoders

/-!
# Refinement on the semantic monad

`RefinedBy U Rv Rs src tgt`: for every environment oracle and every pair of start states related by
`Rs`, for every target internal oracle there is a source internal oracle whose run either ends with
an outcome of the class `U`, read as any behaviour, or **matches** the target's run: same shape, the
same finite trace, values related by `Rv`, final states related by `Rs`, the same outcome; a
diverging run matches only a diverging run with the *same* (possibly infinite) trace stream (docs:
choice layer, "Matching runs"). The class `U` plays the role of the lower layers' parameter
`isUB : ε → Prop`. Here `isUB U r`, a predicate on runs, says that the run `r` ends with an outcome
of the class (docs: choice layer, "Outcomes read as any behaviour").

The environment oracle is shared: both programs read the same answers, and only the internal oracle
is existential on the source (docs: choice layer, "Two oracles in a refinement"). The relation on
states `Rs` is a parameter: a language passes its own relation on its states, and each theorem
assumes only what it needs of it. Since an oracle is read through the counters of the state, an
`Rs` under which the environment answers are really shared relates states with the same
environment counter; `IntEqv` (equal up to the internal counter) is the generic one, under which
refinement is reflexive on relocatable programs (`refines_refl`) and, with equality on values and a
relocatable source, amounts to the inclusion of the target's behaviours in the source's
(`beh_of_refines`, `refines_of_beh`).

**The strength of a refinement** depends on the class `U`, a parameter. A source that reaches the
class under one resolution of its internal choices is refined, from those start states and that
environment oracle, by every target. A semantics that sends more runs to outcomes of the class than
the language reads as any behaviour is still sound for safety: a triple whose outcome postcondition
excludes the class shows that no run reaches it, and so never relies on what those runs do. But its
refinements say less, and nothing at all for a source that reaches the class from every start state
and under every environment oracle (docs: choice layer, "The strength of a refinement").

Contents: `isUB` and `reachesUB_iff_isUB`; `RefinedBy`, `refines_trans` (no side condition on
the programs); `Reloc` ("depends on the internal oracle and counter only through the answers at the
indices it consumes"), the commands that meet it, its closure under `bind` and `iter`, and its
admissibility (`reloc_adm`) (docs: choice layer, "The side condition on the source");
`refines_refl`; `Beh`, `beh_of_refines`, `refines_of_beh`; safety along a refinement
(`triple_of_refines`); and `not_refl_readTick` (without `Reloc`, reflexivity can fail).
Congruence is in `FVM/Core/Choice/Congruence.lean`.

**Credits.** Refinement with the source's internal choices existential and the outcomes of a class
read as any behaviour follows Alive2 (Lopes, Lee, Hur, Liu and Regehr, 2021); here one resolution of
the source matches the whole run of the target, its events and loops included, and the environment
answers are shared. Reading the class as any behaviour in the relation rather than in the monad
follows VeIR's `Interp.isRefinedBy` and Vellvm's `cutUB`. Behaviour sets and safety along a
refinement follow CompCert (Leroy, 2009) (docs: credits, "The choice layer"). Relocation, the side
condition on the source, is FVM's own (docs: credits, "Original to FVM").
-/

open Lean.Order Std.WP

namespace FVM

namespace SemM

variable {ε σ E α β γ : Type}

/-! ## Runs, the class of outcomes, matching -/

/-- A run at fixed oracles and start state, as a value of the trace base (`SemM.run`): the events,
the outcome or returned value, and the final state of a run that halts, or the stream of a run
that never ends. -/
abbrev Res (ε σ E α : Type) := T E (Except ε α × σ)

/-- The run ends with an outcome of the class of outcomes `U`, whatever trace it emitted first. On
the run of a program `x`, `isUB U (x.run o s)` says what `ReachesUB U x o s` says of the program
(`reachesUB_iff_isUB`). A refinement reads such a run of the source as any behaviour, earlier events
included (docs: choice layer, "Outcomes read as any behaviour"; machine layer, "Time travel"). -/
def isUB (U : ε → Prop) : Res ε σ E α → Prop
  | .ret _ (.error e, _) => U e
  | _ => False

/-- **`isUB` is `ReachesUB` on the run**: a program reaches the class `U` at oracles `o` from `s`
exactly when its run there ends with an outcome of the class. -/
theorem reachesUB_iff_isUB (U : ε → Prop) (x : SemM ε σ E α) (o : Orc) (s : σ) :
    ReachesUB U x o s ↔ isUB U (x.run o s) := by
  constructor
  · rintro ⟨l, e, s', h, hu⟩
    rw [h]
    exact hu
  · intro h
    rcases hr : x.run o s with ⟨l, ⟨e | a, s'⟩⟩ | d <;> rw [hr] at h <;> simp only [isUB] at h
    exact ⟨l, e, s', hr, h⟩

/-- Two runs match: the same shape and the same finite trace, values related by `Rv`, the same
outcome, final states related by `Rs`. A diverging run matches only a diverging run with an **equal
trace stream** (`t = t'`, so infinite traces are compared index by index, unknown indices
included). -/
def Match (Rv : α → β → Prop) (Rs : σ → σ → Prop) : Res ε σ E α → Res ε σ E β → Prop
  | .ret l (.ok a, s), .ret l' (.ok b, s') => l = l' ∧ Rv a b ∧ Rs s s'
  | .ret l (.error e, s), .ret l' (.error e', s') => l = l' ∧ e = e' ∧ Rs s s'
  | .div t, .div t' => t = t'
  | _, _ => False

/-- The source run admits the target run: the source reaches the class `U`, read as any behaviour,
or they match. -/
def Admits (U : ε → Prop) (Rv : α → β → Prop) (Rs : σ → σ → Prop) (r : Res ε σ E α)
    (r' : Res ε σ E β) : Prop :=
  isUB U r ∨ Match Rv Rs r r'

/-- **Refinement**: `tgt` refines `src`. For every environment oracle `env` and start states
related by `Rs`, every target internal oracle `i` has a source internal oracle `i'` such that the
source run reaches the class `U` or matches the target run. -/
def RefinedBy (U : ε → Prop) (Rv : α → β → Prop) (Rs : σ → σ → Prop) (src : SemM ε σ E α)
    (tgt : SemM ε σ E β) : Prop :=
  ∀ env ss st, Rs ss st → ∀ i, ∃ i', Admits U Rv Rs (src.run ⟨i', env⟩ ss) (tgt.run ⟨i, env⟩ st)

/-! ## Transitivity -/

variable {U : ε → Prop}

/-- When the target of a match reaches the class, so does its source: they have the same
outcome. -/
theorem isUB_of_match {Rv : α → β → Prop} {Rs : σ → σ → Prop} {r : Res ε σ E α}
    {r' : Res ε σ E β} (h : Match Rv Rs r r') (hu : isUB U r') : isUB U r := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | t <;> rcases r' with ⟨l', ⟨e' | b, s'⟩⟩ | t' <;>
    simp only [Match, isUB] at h hu ⊢
  exact h.2.1 ▸ hu

theorem Match.comp {Rv₁ : α → β → Prop} {Rv₂ : β → γ → Prop} {Rv₃ : α → γ → Prop}
    {Rs₁ Rs₂ Rs₃ : σ → σ → Prop} (hv : ∀ a b c, Rv₁ a b → Rv₂ b c → Rv₃ a c)
    (hs : ∀ a b c, Rs₁ a b → Rs₂ b c → Rs₃ a c) {x : Res ε σ E α} {y : Res ε σ E β}
    {z : Res ε σ E γ} (h₁ : Match Rv₁ Rs₁ x y) (h₂ : Match Rv₂ Rs₂ y z) : Match Rv₃ Rs₃ x z := by
  rcases x with ⟨l₁, ⟨e₁ | a₁, s₁⟩⟩ | t₁ <;> rcases y with ⟨l₂, ⟨e₂ | a₂, s₂⟩⟩ | t₂ <;>
    rcases z with ⟨l₃, ⟨e₃ | a₃, s₃⟩⟩ | t₃ <;> simp only [Match] at h₁ h₂ ⊢
  · exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, hs _ _ _ h₁.2.2 h₂.2.2⟩
  · exact ⟨h₁.1.trans h₂.1, hv _ _ _ h₁.2.1 h₂.2.1, hs _ _ _ h₁.2.2 h₂.2.2⟩
  · exact h₁.trans h₂

theorem Admits.comp {Rv₁ : α → β → Prop} {Rv₂ : β → γ → Prop} {Rv₃ : α → γ → Prop}
    {Rs₁ Rs₂ Rs₃ : σ → σ → Prop} (hv : ∀ a b c, Rv₁ a b → Rv₂ b c → Rv₃ a c)
    (hs : ∀ a b c, Rs₁ a b → Rs₂ b c → Rs₃ a c) {x : Res ε σ E α} {y : Res ε σ E β}
    {z : Res ε σ E γ} (h₁ : Admits U Rv₁ Rs₁ x y) (h₂ : Admits U Rv₂ Rs₂ y z) :
    Admits U Rv₃ Rs₃ x z := by
  rcases h₁ with h₁ | h₁
  · exact .inl h₁
  rcases h₂ with h₂ | h₂
  · exact .inl (isUB_of_match h₁ h₂)
  · exact .inr (Match.comp hv hs h₁ h₂)

/-- **Transitivity**, with no side condition on the programs: the relations compose (`hv`, `hs`),
and two start states related by the composite's relation have a middle state related to each by
the two refinements' relations (`hstart`). -/
theorem refines_trans {Rv₁ : α → β → Prop} {Rv₂ : β → γ → Prop} {Rv₃ : α → γ → Prop}
    {Rs₁ Rs₂ Rs₃ : σ → σ → Prop} (hstart : ∀ a c, Rs₃ a c → ∃ b, Rs₁ a b ∧ Rs₂ b c)
    (hv : ∀ a b c, Rv₁ a b → Rv₂ b c → Rv₃ a c) (hs : ∀ a b c, Rs₁ a b → Rs₂ b c → Rs₃ a c)
    {x : SemM ε σ E α} {y : SemM ε σ E β} {z : SemM ε σ E γ}
    (h₁ : RefinedBy U Rv₁ Rs₁ x y) (h₂ : RefinedBy U Rv₂ Rs₂ y z) : RefinedBy U Rv₃ Rs₃ x z := by
  intro env sx sz hxz i
  obtain ⟨sy, hxy, hyz⟩ := hstart sx sz hxz
  obtain ⟨i₁, hi₁⟩ := h₂ env sy sz hyz i
  obtain ⟨i₀, hi₀⟩ := h₁ env sx sy hxy i₁
  exact ⟨i₀, Admits.comp hv hs hi₀ hi₁⟩

/-- Transitivity for one value relation and one state preorder. -/
theorem RefinedBy.trans {Rv : α → α → Prop} {Rs : σ → σ → Prop}
    (hvt : ∀ a b c, Rv a b → Rv b c → Rv a c) (hsr : ∀ s, Rs s s)
    (hst : ∀ a b c, Rs a b → Rs b c → Rs a c) {x y z : SemM ε σ E α}
    (h₁ : RefinedBy U Rv Rs x y) (h₂ : RefinedBy U Rv Rs y z) : RefinedBy U Rv Rs x z :=
  refines_trans (fun a _ h => ⟨a, hsr a, h⟩) hvt hst h₁ h₂

/-! ## Runs of `bind` over `T`, case by case -/

section RunBind

variable {x : SemM ε σ E α} {f : α → SemM ε σ E β} {o : Orc} {s s₁ : σ} {l : List E}

theorem run_bind_div {d : Str E} (h : x.run o s = .div d) : (x >>= f).run o s = .div d := by
  rw [run_bind, h]; rfl

theorem run_bind_ok {a : α} (h : x.run o s = .ret l (.ok a, s₁)) :
    (x >>= f).run o s = T.prepend l ((f a).run o s₁) := by
  rw [run_bind, h]; rfl

theorem run_bind_error {e : ε} (h : x.run o s = .ret l (.error e, s₁)) :
    (x >>= f).run o s = .ret l (.error e, s₁) := by
  rw [run_bind, h]; simp

end RunBind

/-! ## Prepending a common trace preserves `Admits` -/

@[simp] theorem isUB_prepend (l : List E) (r : Res ε σ E α) :
    isUB U (T.prepend l r) ↔ isUB U r := by
  rcases r with ⟨l', ⟨e | a, s⟩⟩ | d <;> simp [isUB, T.prepend]

theorem Match.prepend {Rv : α → β → Prop} {Rs : σ → σ → Prop} {r : Res ε σ E α}
    {r' : Res ε σ E β} (l : List E) (h : Match Rv Rs r r') :
    Match Rv Rs (T.prepend l r) (T.prepend l r') := by
  rcases r with ⟨l₁, ⟨e | a, s⟩⟩ | d <;> rcases r' with ⟨l₂, ⟨e' | b, s'⟩⟩ | d' <;>
    simp only [Match, T.prepend] at h ⊢
  · exact ⟨by rw [h.1], h.2⟩
  · exact ⟨by rw [h.1], h.2⟩
  · rw [h]

theorem Admits.prepend {Rv : α → β → Prop} {Rs : σ → σ → Prop} {r : Res ε σ E α}
    {r' : Res ε σ E β} (l : List E) (h : Admits U Rv Rs r r') :
    Admits U Rv Rs (T.prepend l r) (T.prepend l r') := by
  rcases h with h | h
  · exact .inl ((isUB_prepend l r).mpr h)
  · exact .inr (h.prepend l)

/-- Of two matching runs, one reaches the class iff the other does: they have the same
outcome. -/
theorem Match.isUB_iff {Rv : α → β → Prop} {Rs : σ → σ → Prop} {r : Res ε σ E α}
    {r' : Res ε σ E β} (h : Match Rv Rs r r') : isUB U r ↔ isUB U r' := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | t <;> rcases r' with ⟨l', ⟨e' | b, s'⟩⟩ | t' <;>
    simp only [Match, isUB] at h ⊢
  rw [h.2.1]

/-! ## Order facts on runs -/

theorem run_le {x y : SemM ε σ E α} (h : x ⊑ y) (o : Orc) (s : σ) : x.run o s ⊑ y.run o s :=
  h o s

theorem run_ret_of_le {x y : SemM ε σ E α} (h : x ⊑ y) {o : Orc} {s : σ} {l : List E}
    {p : Except ε α × σ} (hx : x.run o s = .ret l p) : y.run o s = .ret l p := by
  have := run_le h o s
  rw [hx] at this
  exact T.eq_of_ret_le this

/-- A chain's supremum ends only where one of its elements does. -/
theorem csup_run_ret {c : SemM ε σ E α → Prop} (hc : chain c) {o : Orc} {s : σ} {l : List E}
    {p : Except ε α × σ} (h : (CCPO.csup hc).run o s = .ret l p) :
    ∃ x, c x ∧ x.run o s = .ret l p :=
  adm_run (Q := fun y => y = .ret l p → ∃ x, c x ∧ x.run o s = .ret l p)
    (T.adm_of_div _ fun _ h => by cases h) o s c hc (fun x hx hxp => ⟨x, hx, hxp⟩) h

/-- A chain's supremum emits an event at index `n` only where one of its elements does. -/
theorem csup_run_events {c : SemM ε σ E α → Prop} (hc : chain c) {o : Orc} {s : σ} {n : Nat}
    {e : E} (h : ((CCPO.csup hc).run o s).events n = some e) :
    ∃ x, c x ∧ (x.run o s).events n = some e :=
  adm_run (Q := fun y => y.events n = some e → ∃ x, c x ∧ (x.run o s).events n = some e)
    (T.adm_of_adm_div _ (admissible_apply (β := fun _ : Nat => Option E)
      (fun _ y => y = some e → ∃ x, c x ∧ (x.run o s).events n = some e) n
      (Option.admissible_eq_some _ e)))
    o s c hc (fun x hx hxp => ⟨x, hx, hxp⟩) h

/-! ## The internal counter

A run reads the internal oracle at the internal counter (`HasTicks.tick s .int`). `atInt s n`
moves that counter and nothing else; `IntEqv` relates states that differ at most there. -/

section Counter

variable [HasTicks σ]
open HasTicks

/-- The state `s` with its internal counter set to `n`; every other field, the environment
counter included, unchanged. -/
def atInt (s : σ) (n : Nat) : σ := setTicks s ⟨n, (ticks s).env⟩

@[simp] theorem tick_atInt_int (s : σ) (n : Nat) : tick (atInt s n) .int = n := by
  simp [atInt, tick]

@[simp] theorem tick_atInt_env (s : σ) (n : Nat) : tick (atInt s n) .env = tick s .env := by
  simp [atInt, tick]

@[simp] theorem atInt_atInt (s : σ) (n m : Nat) : atInt (atInt s n) m = atInt s m := by
  simp [atInt]

@[simp] theorem atInt_self (s : σ) : atInt s (tick s .int) = s :=
  setTicks_ticks s

theorem bump_atInt_int (s : σ) (t : Nat) : bump (atInt s t) .int = atInt (bump s .int) (t + 1) := by
  simp [bump, atInt]

theorem bump_atInt_env (s : σ) (t : Nat) : bump (atInt s t) .env = atInt (bump s .env) t := by
  simp [bump, atInt]

/-- States equal up to the internal counter. The counter is the oracle's bookkeeping, not an
observation; the environment counter is kept, so both sides read the same environment answers.
For this state relation, with a reflexive relation on values, refinement is reflexive on
relocatable programs (`refines_refl`); with equality on values it puts the target's behaviours
among the source's (`beh_of_refines`), and the converse holds for a relocatable source
(`refines_of_beh`). -/
def IntEqv (s s' : σ) : Prop := atInt s 0 = atInt s' 0

theorem IntEqv.refl (s : σ) : IntEqv s s := rfl
theorem IntEqv.symm {s s' : σ} (h : IntEqv s s') : IntEqv s' s := Eq.symm h
theorem IntEqv.trans {s s' s'' : σ} (h : IntEqv s s') (h' : IntEqv s' s'') : IntEqv s s'' :=
  Eq.trans h h'

@[simp] theorem intEqv_atInt_left (s : σ) (n : Nat) : IntEqv (atInt s n) s := by
  simp [IntEqv]

@[simp] theorem intEqv_atInt_right (s : σ) (n : Nat) : IntEqv s (atInt s n) := by
  simp [IntEqv]

/-- A state is its `IntEqv` partner with its own internal counter. -/
theorem IntEqv.eq_atInt {s s' : σ} (h : IntEqv s s') : s = atInt s' (tick s .int) := by
  have : atInt (atInt s 0) (tick s .int) = atInt (atInt s' 0) (tick s .int) := by
    rw [show atInt s 0 = atInt s' 0 from h]
  simpa using this

theorem IntEqv.tick_env {s s' : σ} (h : IntEqv s s') : tick s .env = tick s' .env := by
  have := congrArg (tick · .env) (show atInt s 0 = atInt s' 0 from h)
  simpa using this

theorem setTicks_atInt (s : σ) (n : Nat) (t : Ticks) : setTicks (atInt s n) t = setTicks s t := by
  simp [atInt]

/-- An internal choice changes the state only up to `IntEqv`. -/
@[simp] theorem intEqv_bump_int_left {s s' : σ} : IntEqv (bump s .int) s' ↔ IntEqv s s' := by
  have : atInt (bump s .int) 0 = atInt s 0 := by simp [atInt, bump]
  simp only [IntEqv, this]

@[simp] theorem intEqv_bump_int_right {s s' : σ} : IntEqv s (bump s' .int) ↔ IntEqv s s' := by
  have : atInt (bump s' .int) 0 = atInt s' 0 := by simp [atInt, bump]
  simp only [IntEqv, this]

/-- Both sides reading an environment answer keep `IntEqv`. -/
theorem IntEqv.bump_env {s s' : σ} (h : IntEqv s s') : IntEqv (bump s .env) (bump s' .env) := by
  have he := h.tick_env
  simp only [tick, Ticks.get_env] at he
  show atInt (bump s .env) 0 = atInt (bump s' .env) 0
  simp only [atInt, bump, ticks_setTicks, setTicks_setTicks, Ticks.bump_env]
  rw [← setTicks_atInt s 0, ← setTicks_atInt s' 0, show atInt s 0 = atInt s' 0 from h, he]

/-- A run relocated from internal counter `n` to `t`: the final internal counter moves by the
same amount, nothing else changes. -/
def shiftRes (n t : Nat) : Res ε σ E α → Res ε σ E α
  | .ret l (r, s₁) => .ret l (r, atInt s₁ (t + (tick s₁ .int - n)))
  | .div d => .div d

@[simp] theorem isUB_shiftRes (n t : Nat) (r : Res ε σ E α) :
    isUB U (shiftRes n t r) ↔ isUB U r := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | d <;> simp [shiftRes, isUB]

/-- The run of a decoded choice: no events, the answer of oracle `k` at its counter decoded, and
that counter advanced. -/
@[simp] theorem run_decode (k : ChoiceKind) (dec : Nat → α) (o : Orc) (s : σ) :
    SemM.run (decode k dec : SemM ε σ E α) o s =
      .ret [] (.ok (dec (o.get k (tick s k))), bump s k) :=
  rfl

@[simp] theorem run_choose (k : ChoiceKind) (o : Orc) (s : σ) :
    SemM.run (choose k : SemM ε σ E Nat) o s = .ret [] (.ok (o.get k (tick s k)), bump s k) :=
  rfl

/-! ## `Reloc`: a run depends on the internal oracle only through the indices it consumes -/

/-- **`Reloc x`**: the run of `x` depends on the internal oracle and counter only through the
answers at the indices it consumes, relative to its start counter. Run again with its internal
counter set to any `t`, under an internal oracle shifted to match, the program behaves the same:

* a run that halts ends with its internal counter at or after its start counter (in between, it
  may set the counter back and read an index again); relocated to counter `t`, with an internal
  oracle whose answers from `t` on are those of the original one from the start counter on, over
  the indices it consumes, it gives the same trace, result or outcome, and final state, except for
  the internal counter, which is shifted by the same amount;
* the trace of any run (in particular a diverging one) is below the trace of the run relocated to
  `t` with an internal oracle whose answers from `t` on are those of the original one from the
  start counter on. (Applied in both directions, this makes the two traces equal; with the first
  point, a diverging run relocates to a diverging run with the same stream: `Reloc.div`.)

The environment oracle and counter are untouched. `pure`, `throw`, `emit`, `choose`, `decode` and
the decoders' commands satisfy `Reloc` (`reloc_pure`, `reloc_throw`, `reloc_emit`, `reloc_choose`,
`reloc_decode`), and `either` and `chooseDef` do over relocatable computations (`reloc_either`,
`reloc_chooseDef`). A command that reads no oracle and always halts does when its events and its
result or outcome ignore the internal counter and its new state neither depends on that counter nor
changes it (`reloc_of_stateFn`), such as a `modify` whose function neither reads nor changes the
internal counter (`reloc_modify`); a `get` of the whole state or a `set` of a whole new state does
not, but a `get` followed by a relocatable continuation that ignores the internal counter does
(`reloc_get_bind`), and so does `liftExcept` (`reloc_liftExcept`). `Reloc` is closed under `bind`
(`reloc_bind`), hence under `map` and the list loops (`reloc_map`, `reloc_mapM`, `reloc_forIn`,
`reloc_foldlM`), and admissible (`reloc_adm`), hence closed under `iter` (`reloc_iter`). -/
def Reloc (x : SemM ε σ E α) : Prop :=
  ∀ i env s,
    (∀ l r s₁, x.run ⟨i, env⟩ s = .ret l (r, s₁) → tick s .int ≤ tick s₁ .int ∧
      ∀ i' t, (∀ j, tick s .int + j < tick s₁ .int → i' (t + j) = i (tick s .int + j)) →
        x.run ⟨i', env⟩ (atInt s t) = .ret l (r, atInt s₁ (t + (tick s₁ .int - tick s .int)))) ∧
    (∀ i' t, (∀ j, i' (t + j) = i (tick s .int + j)) →
      (x.run ⟨i, env⟩ s).events ⊑ (x.run ⟨i', env⟩ (atInt s t)).events)

section RelocLemmas

variable {x : SemM ε σ E α} {i i' env : Oracle} {s s₁ : σ} {l : List E} {r : Except ε α}
  {t : Nat}

theorem Reloc.mono (hx : Reloc x) (h : x.run ⟨i, env⟩ s = .ret l (r, s₁)) :
    tick s .int ≤ tick s₁ .int :=
  ((hx i env s).1 l r s₁ h).1

theorem Reloc.ret (hx : Reloc x) (h : x.run ⟨i, env⟩ s = .ret l (r, s₁))
    (ho : ∀ j, tick s .int + j < tick s₁ .int → i' (t + j) = i (tick s .int + j)) :
    x.run ⟨i', env⟩ (atInt s t) = .ret l (r, atInt s₁ (t + (tick s₁ .int - tick s .int))) :=
  ((hx i env s).1 l r s₁ h).2 i' t ho

/-- A diverging run relocates to a diverging run with the same trace stream. -/
theorem Reloc.div (hx : Reloc x) {d : Str E} (h : x.run ⟨i, env⟩ s = .div d)
    (ho : ∀ j, i' (t + j) = i (tick s .int + j)) : x.run ⟨i', env⟩ (atInt s t) = .div d := by
  cases h' : x.run ⟨i', env⟩ (atInt s t) with
  | ret l p =>
    obtain ⟨r, s₁⟩ := p
    have := hx.ret (i' := i) (t := tick s .int) h' (fun j _ => by
      rw [tick_atInt_int]; exact (ho j).symm)
    rw [atInt_atInt, atInt_self, h] at this; cases this
  | div d' =>
    have h1 := (hx i env s).2 i' t ho
    have h2 := (hx i' env (atInt s t)).2 i (tick s .int) (fun j => by
      rw [tick_atInt_int]; exact (ho j).symm)
    rw [atInt_atInt, atInt_self] at h2
    rw [h, h'] at h1; rw [h, h'] at h2
    simp only [T.events_div] at h1 h2
    rw [PartialOrder.rel_antisymm h2 h1]

/-- **Relocation** of an arbitrary run, when the internal oracles agree from the start counter. -/
theorem Reloc.eq (hx : Reloc x) (ho : ∀ j, i' (t + j) = i (tick s .int + j)) :
    x.run ⟨i', env⟩ (atInt s t) = shiftRes (tick s .int) t (x.run ⟨i, env⟩ s) := by
  cases h : x.run ⟨i, env⟩ s with
  | ret l p => obtain ⟨r, s₁⟩ := p; exact hx.ret h (fun j _ => ho j)
  | div d => exact hx.div h ho

/-- Locality: agreement on the consumed segment suffices. -/
theorem Reloc.local (hx : Reloc x) (h : x.run ⟨i, env⟩ s = .ret l (r, s₁))
    (ho : ∀ j, tick s .int ≤ j → j < tick s₁ .int → i' j = i j) :
    x.run ⟨i', env⟩ s = .ret l (r, s₁) := by
  have hm := hx.mono h
  have := hx.ret (i' := i') (t := tick s .int) h (fun j hj => ho _ (Nat.le_add_right _ _) hj)
  rwa [atInt_self, show tick s .int + (tick s₁ .int - tick s .int) = tick s₁ .int by omega,
    atInt_self] at this

/-- Future-only dependence: agreement from the start counter on gives the same run. -/
theorem Reloc.same (hx : Reloc x) (ho : ∀ j, tick s .int ≤ j → i' j = i j) :
    x.run ⟨i', env⟩ s = x.run ⟨i, env⟩ s := by
  cases h : x.run ⟨i, env⟩ s with
  | ret l p => obtain ⟨r, s₁⟩ := p; exact hx.local h (fun j hj _ => ho j hj)
  | div d =>
    have := hx.div (i' := i') (t := tick s .int) h (fun j => ho _ (Nat.le_add_right _ _))
    rwa [atInt_self] at this

end RelocLemmas

/-! ### Relocatable commands; `Reloc` is closed under `bind` -/

/-- A command that reads no oracle, always halts, and does not move the internal counter: its
trace, result or outcome, and new state are functions of the state that ignore the internal
counter (`hl`, `hr`) and commute with it (`hg`). Covers `pure`, `throw`, `emit`, and the commands
of a language on its own state that neither read nor change the internal counter, such as a
`modify` whose function neither reads nor changes it; not a `get` of the whole state or a `set` of
a whole new state. -/
theorem reloc_of_stateFn {x : SemM ε σ E α} (l : σ → List E) (r : σ → Except ε α) (g : σ → σ)
    (h : ∀ o s, x.run o s = .ret (l s) (r s, g s)) (hl : ∀ s t, l (atInt s t) = l s)
    (hr : ∀ s t, r (atInt s t) = r s) (hg : ∀ s t, g (atInt s t) = atInt (g s) t) : Reloc x := by
  have htick : ∀ s, tick (g s) .int = tick s .int := fun s => by
    have := congrArg (tick · .int) (hg s (tick s .int))
    simpa using this
  intro i env s
  refine ⟨fun l' r' s₁ hx => ?_, fun i' t _ => ?_⟩
  · rw [h] at hx
    cases hx
    refine ⟨by rw [htick]; exact Nat.le_refl _, fun i' t _ => ?_⟩
    rw [h, hl, hr, hg, htick, Nat.sub_self, Nat.add_zero]
  · rw [h, h, hl]; exact PartialOrder.rel_refl

theorem reloc_pure (a : α) : Reloc (pure a : SemM ε σ E α) :=
  reloc_of_stateFn (fun _ => []) (fun _ => .ok a) id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem reloc_throw (e : ε) : Reloc (throw e : SemM ε σ E α) :=
  reloc_of_stateFn (fun _ => []) (fun _ => .error e) id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem reloc_emit (e : E) : Reloc (emit e : SemM ε σ E Unit) :=
  reloc_of_stateFn (fun _ => [e]) (fun _ => .ok ()) id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- A decoded choice of either kind: an internal choice reads its index and advances the
counter; an environment answer leaves the internal counter. -/
theorem reloc_decode (k : ChoiceKind) (dec : Nat → α) :
    Reloc (decode k dec : SemM ε σ E α) := by
  intro i env s
  refine ⟨fun l r s₁ hx => ?_, fun i' t _ => ?_⟩
  · cases hx
    cases k with
    | int =>
      refine ⟨by simp, fun i' t ho => ?_⟩
      have h0 := ho 0 (by simp)
      simp only [Nat.add_zero] at h0
      show Pure.pure _ = _
      simp [bump_atInt_int, h0]
    | env =>
      refine ⟨by simp [tick_bump_of_ne], fun i' t _ => ?_⟩
      show Pure.pure _ = _
      simp [bump_atInt_env, tick_bump_of_ne]
  · exact PartialOrder.rel_refl

theorem reloc_choose (k : ChoiceKind) : Reloc (choose k : SemM ε σ E Nat) :=
  reloc_decode k id

theorem reloc_bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} (hx : Reloc x)
    (hf : ∀ a, Reloc (f a)) : Reloc (x >>= f) := by
  intro i env s
  refine ⟨fun l r s₂ h => ?_, fun i' t ho => ?_⟩
  · cases e : x.run ⟨i, env⟩ s with
    | div d => rw [run_bind_div e] at h; cases h
    | ret l₁ p =>
      obtain ⟨_ | a, s₁⟩ := p
      · rw [run_bind_error e] at h
        cases h
        exact ⟨hx.mono e, fun i' t ho => by rw [run_bind_error (hx.ret e ho)]⟩
      · rw [run_bind_ok e] at h
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        have hm₁ := hx.mono e
        have hm₂ := (hf a).mono h₂
        refine ⟨Nat.le_trans hm₁ hm₂, fun i' t ho => ?_⟩
        rw [run_bind_ok (hx.ret e (fun j hj => ho j (by omega)))]
        have := (hf a).ret (i' := i') (t := t + (tick s₁ .int - tick s .int)) h₂ (fun j hj => by
          have := ho (tick s₁ .int - tick s .int + j) (by omega)
          rw [← Nat.add_assoc] at this; rw [this]; congr 1; omega)
        rw [this]
        simp only [T.prepend_ret]
        congr 3; omega
  · cases e : x.run ⟨i, env⟩ s with
    | div d =>
      rw [run_bind_div e, run_bind_div (hx.div e ho)]
    | ret l₁ p =>
      obtain ⟨_ | a, s₁⟩ := p
      · rw [run_bind_error e, run_bind_error (hx.ret e (fun j _ => ho j))]
        exact PartialOrder.rel_refl
      · have hm₁ := hx.mono e
        rw [run_bind_ok e, run_bind_ok (hx.ret e (fun j _ => ho j)), T.events_prepend,
          T.events_prepend]
        refine Str.prepend_mono l₁ ((hf a i env s₁).2 i' _ fun j => ?_)
        have := ho (tick s₁ .int - tick s .int + j)
        rw [← Nat.add_assoc] at this; rw [this]; congr 1; omega

theorem reloc_map {x : SemM ε σ E α} (f : α → β) (hx : Reloc x) : Reloc (f <$> x) := by
  rw [← bind_pure_comp]; exact reloc_bind hx fun _ => reloc_pure _

/-- Reading the state through an accessor that ignores the internal counter is relocatable. -/
theorem reloc_get_bind {k : σ → SemM ε σ E α} (hk : ∀ s t, k (atInt s t) = k s)
    (hk' : ∀ s, Reloc (k s)) : Reloc (get >>= k) := by
  have e : ∀ o s, (get >>= k).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (show (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) from rfl),
      T.prepend_nil]
  intro i env s
  obtain ⟨h1, h2⟩ := hk' s i env s
  refine ⟨fun l r s₁ hx => ?_, fun i' t ho => ?_⟩
  · rw [e] at hx
    obtain ⟨hle, hrel⟩ := h1 l r s₁ hx
    exact ⟨hle, fun i' t ho => by rw [e, hk]; exact hrel i' t ho⟩
  · rw [e, e, hk]; exact h2 i' t ho

/-- A state update commuting with the internal counter is relocatable. -/
theorem reloc_modify {f : σ → σ} (hf : ∀ s t, f (atInt s t) = atInt (f s) t) :
    Reloc (modify f : SemM ε σ E PUnit) :=
  reloc_of_stateFn (fun _ => []) (fun _ => .ok ⟨⟩) f (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) hf

/-- Lifting an `Except ε` result is relocatable. -/
theorem reloc_liftExcept (x : Except ε α) : Reloc (liftExcept x : SemM ε σ E α) := by
  cases x
  · exact reloc_throw _
  · exact reloc_pure _

theorem reloc_mapM {f : α → SemM ε σ E β} (hf : ∀ a, Reloc (f a)) :
    ∀ l : List α, Reloc (l.mapM f)
  | [] => reloc_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact reloc_bind (hf a) fun _ => reloc_bind (reloc_mapM hf l) fun _ => reloc_pure _

theorem reloc_forIn {f : α → γ → SemM ε σ E (ForInStep γ)} (hf : ∀ a b, Reloc (f a b)) :
    ∀ (l : List α) (b : γ), Reloc (forIn l b f)
  | [], b => reloc_pure b
  | a :: l, b => by
    rw [List.forIn_cons]
    refine reloc_bind (hf a b) fun r => ?_
    cases r
    · exact reloc_pure _
    · exact reloc_forIn hf l _

theorem reloc_foldlM {f : γ → α → SemM ε σ E γ} (hf : ∀ b a, Reloc (f b a)) :
    ∀ (l : List α) (b : γ), Reloc (l.foldlM f b)
  | [], b => reloc_pure b
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact reloc_bind (hf b a) fun c => reloc_foldlM hf l c

theorem reloc_either (k : ChoiceKind) {x y : SemM ε σ E α} (hx : Reloc x) (hy : Reloc y) :
    Reloc (either k x y) :=
  reloc_bind (reloc_decode k _) fun b => by cases b <;> simpa

theorem reloc_chooseDef (k : ChoiceKind) (defs : List (SemM ε σ E α)) (hne : defs ≠ [])
    (h : ∀ x ∈ defs, Reloc x) : Reloc (chooseDef k defs hne) :=
  reloc_bind (reloc_choose k) fun _ => h _ (List.getElem_mem _)

/-! ### `Reloc` is admissible, hence closed under `iter` -/

theorem reloc_adm : admissible (fun x : SemM ε σ E α => Reloc x) := by
  intro c hc hall i env s
  refine ⟨fun l r s₁ h => ?_, fun i' t ho => ?_⟩
  · obtain ⟨x, hx, hxs⟩ := csup_run_ret hc h
    obtain ⟨hm, hr⟩ := (hall x hx i env s).1 l r s₁ hxs
    exact ⟨hm, fun i' t ho => run_ret_of_le (le_csup hc hx) (hr i' t ho)⟩
  · refine Str.le_iff.mpr fun n e h => ?_
    obtain ⟨x, hx, hxs⟩ := csup_run_events hc h
    have h2 := Str.le_iff.mp ((hall x hx i env s).2 i' t ho) n e hxs
    exact Str.le_iff.mp (T.events_mono (run_le (le_csup hc hx) _ _)) n e h2

/-- `Reloc` is closed under `iter`: fixpoint induction with the admissible `reloc_adm`. -/
theorem reloc_iter {S R : Type} {step : S → SemM ε σ E (S ⊕ R)} (h : ∀ s, Reloc (step s)) :
    ∀ s, Reloc (iter step s) :=
  iter_closed (m := SemM ε σ E) Reloc reloc_pure (fun _ _ hx hf => reloc_bind hx hf)
    reloc_adm step h

/-! ## Reflexivity -/

/-- Relocation between start states equal up to the internal counter, with internal oracles
aligned at the two counters, gives matching runs. The workhorse of reflexivity and of every
"re-align the oracle" refinement (dropping or reordering choices). -/
theorem Reloc.match_shift {Rv : α → α → Prop} (hR : ∀ a, Rv a a) {x : SemM ε σ E α}
    (hx : Reloc x) {i i' env : Oracle} {ss st : σ} (hst : IntEqv ss st)
    (ho : ∀ j, i' (tick ss .int + j) = i (tick st .int + j)) :
    Match Rv IntEqv (x.run ⟨i', env⟩ ss) (x.run ⟨i, env⟩ st) := by
  have e := hx.eq (i := i) (i' := i') (env := env) (s := st) (t := tick ss .int) ho
  rw [← hst.eq_atInt] at e
  rw [e]
  rcases x.run ⟨i, env⟩ st with ⟨l, ⟨e' | a, s₁⟩⟩ | d <;> simp [shiftRes, Match, hR]


/-- **Reflexivity**, for relocatable programs, a reflexive relation on values and states equal up
to the internal counter: the source re-aligns the target's internal oracle to its own counter.
It can fail without `Reloc` (`not_refl_readTick`). -/
theorem refines_refl {Rv : α → α → Prop} (hR : ∀ a, Rv a a) {x : SemM ε σ E α} (hx : Reloc x) :
    RefinedBy U Rv IntEqv x x := fun _ ss st hst i =>
  ⟨fun j => i (tick st .int + (j - tick ss .int)), .inr (hx.match_shift hR hst (fun j => by simp))⟩

/-! ## Behaviour sets: `RefinedBy U Eq IntEqv` gives inclusion; the converse needs `Reloc` -/

/-- The observation of a run: the final internal counter of a run that halts is set to 0, and so
forgotten; a run that never ends is unchanged. -/
def obs : Res ε σ E α → Res ε σ E α
  | .ret l (r, s₁) => .ret l (r, atInt s₁ 0)
  | .div d => .div d

/-- **Behaviour set** of `x` from `s` under the environment oracle `env`, with the class `U` read as
any behaviour: if the run under some internal oracle reaches the class, every behaviour; otherwise
the observations of the runs. A diverging run's behaviour is its trace stream. It is the reading of
`SemM.behAny U x env s`, with the final internal counter forgotten (`obs`): `BehAny` of the observed
runs. -/
def Beh (U : ε → Prop) (x : SemM ε σ E α) (env : Oracle) (s : σ) (b : Res ε σ E α) : Prop :=
  BehAny (fun i => isUB U (x.run ⟨i, env⟩ s)) (fun i => obs (x.run ⟨i, env⟩ s)) b

theorem obs_of_match {r r' : Res ε σ E α} (h : Match Eq IntEqv r r') : obs r = obs r' := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | d <;> rcases r' with ⟨l', ⟨e' | b, s'⟩⟩ | d' <;>
    simp only [Match] at h <;> simp only [obs]
  · obtain ⟨rfl, rfl, h⟩ := h; rw [show atInt s 0 = atInt s' 0 from h]
  · obtain ⟨rfl, rfl, h⟩ := h; rw [show atInt s 0 = atInt s' 0 from h]
  · rw [h]

theorem match_of_obs {r r' : Res ε σ E α} (h : obs r = obs r') : Match Eq IntEqv r r' := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | d <;> rcases r' with ⟨l', ⟨e' | b, s'⟩⟩ | d' <;>
    simp [obs] at h <;> simp only [Match, IntEqv] <;> exact h

@[simp] theorem obs_shiftRes (n t : Nat) (r : Res ε σ E α) : obs (shiftRes n t r) = obs r := by
  rcases r with ⟨l, ⟨e | a, s⟩⟩ | d <;> simp [shiftRes, obs]

/-- **The behaviour-set view is a corollary**: refinement with `Rv := Eq`, `Rs := IntEqv` puts the
target's behaviours among the source's, from every start state and under every environment
oracle. -/
theorem beh_of_refines {src tgt : SemM ε σ E α} (h : RefinedBy U Eq IntEqv src tgt) (env : Oracle)
    (s : σ) : ∀ b, Beh U tgt env s b → Beh U src env s b := by
  rintro b (⟨i, hu⟩ | ⟨i, hnu, hb⟩)
  · obtain ⟨i', h'⟩ := h env s s (IntEqv.refl s) i
    rcases h' with hu' | hm
    · exact .inl ⟨i', hu'⟩
    · exact .inl ⟨i', hm.isUB_iff.mpr hu⟩
  · obtain ⟨i', h'⟩ := h env s s (IntEqv.refl s) i
    rcases h' with hu' | hm
    · exact .inl ⟨i', hu'⟩
    · exact .inr ⟨i', fun hu' => hnu (hm.isUB_iff.mp hu'), (obs_of_match hm).trans hb⟩

/-- Converse of `beh_of_refines` for a relocatable source: the two views coincide. -/
theorem refines_of_beh {src tgt : SemM ε σ E α} (hs : Reloc src)
    (h : ∀ env s b, Beh U tgt env s b → Beh U src env s b) : RefinedBy U Eq IntEqv src tgt := by
  intro env ss st hst i
  have reloc : ∀ i', src.run ⟨fun j => i' (tick st .int + (j - tick ss .int)), env⟩ ss =
      shiftRes (tick st .int) (tick ss .int) (src.run ⟨i', env⟩ st) := fun i' => by
    have e := hs.eq (i := i') (i' := fun j => i' (tick st .int + (j - tick ss .int)))
      (env := env) (s := st) (t := tick ss .int) (fun j => by simp)
    rwa [← hst.eq_atInt] at e
  have hb : Beh U tgt env st (obs (tgt.run ⟨i, env⟩ st)) := by
    by_cases hu : isUB U (tgt.run ⟨i, env⟩ st)
    · exact .inl ⟨i, hu⟩
    · exact .inr ⟨i, hu, rfl⟩
  rcases h env st _ hb with ⟨i', hu⟩ | ⟨i', _, hob⟩
  · exact ⟨_, .inl (by rw [reloc i', isUB_shiftRes]; exact hu)⟩
  · exact ⟨_, .inr (by rw [reloc i']; exact match_of_obs (by rw [obs_shiftRes]; exact hob))⟩

end Counter

/-! ## Safety along a refinement -/

/-- **Safety along a refinement**: a triple proved on the source gives a triple of every target
that refines it, whatever its divergence postcondition, the same on both sides (partial, total, or a
trace property: a diverging target diverges like its source, with the same trace). Side
conditions: the outcome postcondition `EU` excludes the class `U` (an outcome of the class in the
source is read as any behaviour); a target start state satisfying the precondition has an
`Rs`-related source start state satisfying it under every internal oracle (`hstart`, since the
refinement, not the proof, picks the source's resolution; with a reflexive `Rs`, it holds when the
precondition does not read the internal oracle); the postconditions are transported along `Rv`/`Rs`,
under the shared environment oracle and any internal oracles (`hpost`, `heu`). -/
theorem triple_of_refines {Rv : α → β → Prop} {Rs : σ → σ → Prop} {src : SemM ε σ E α}
    {tgt : SemM ε σ E β} (h : RefinedBy U Rv Rs src tgt) {pre : Assn σ E}
    {post_s : α → Assn σ E} {post_t : β → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (hub : ∀ e s l, EU e s l → ¬ U e)
    (hstart : ∀ i env st l, pre ⟨i, env⟩ st l → ∃ ss, Rs ss st ∧ ∀ i', pre ⟨i', env⟩ ss l)
    (hpost : ∀ a b i i' env s s' l, Rv a b → Rs s s' → post_s a ⟨i', env⟩ s l →
      post_t b ⟨i, env⟩ s' l)
    (heu : ∀ e s s' l, Rs s s' → EU e s l → EU e s' l)
    (hsrc : Triple src pre post_s (EU, D)) : Triple tgt pre post_t (EU, D) := by
  refine (triple_iff _ _ _ _).mpr fun o st l hp => ?_
  obtain ⟨i, env⟩ := o
  obtain ⟨ss, hrs, hp'⟩ := hstart i env st l hp
  obtain ⟨i', hr⟩ := h env ss st hrs i
  have hw := (triple_iff _ _ _ _).mp hsrc ⟨i', env⟩ ss l (hp' i')
  rw [wp_eq] at hw ⊢
  generalize src.run ⟨i', env⟩ ss = r at hw hr
  generalize tgt.run ⟨i, env⟩ st = r' at hr ⊢
  rcases hr with hu | hm
  · rcases r with ⟨l₁, ⟨e | a, s₁⟩⟩ | d <;> simp only [isUB] at hu
    exact (hub _ _ _ hw hu).elim
  · rcases r with ⟨l₁, ⟨e | a, s₁⟩⟩ | d <;> rcases r' with ⟨l₂, ⟨e' | b, s₂⟩⟩ | d' <;>
      simp only [Match] at hm hw ⊢
    · obtain ⟨rfl, rfl, hs⟩ := hm; exact heu _ _ _ _ hs hw
    · obtain ⟨rfl, hv, hs⟩ := hm; exact hpost _ _ _ _ _ _ _ _ hv hs hw
    · subst hm; exact hw

/-! ## Without `Reloc`: a program that reads the counter -/

/-- A program that observes the internal counter, which no relocatable command does. -/
def readTick : SemM ε Ticks E Nat := fun _ => ExceptT.mk fun s => pure (.ok s.int, s)

theorem readTick_run (o : Orc) (s : Ticks) :
    (readTick : SemM ε Ticks E Nat).run o s = .ret [] (.ok s.int, s) := rfl

theorem not_reloc_readTick : ¬ Reloc (readTick : SemM ε Ticks E Nat) := by
  intro h
  have := ((h (fun _ => 0) (fun _ => 0) ⟨0, 0⟩).1 [] (.ok 0) ⟨0, 0⟩ (readTick_run _ _)).2
    (fun _ => 0) 1 (fun _ _ => rfl)
  rw [readTick_run] at this
  simp [atInt] at this

/-- A program that reads its internal counter (`readTick`) does not refine itself from two states
that differ only in the internal counter: the source cannot re-align its counter. -/
theorem not_refl_readTick : ¬ RefinedBy U Eq IntEqv (readTick : SemM ε Ticks E Nat) readTick := by
  intro h
  obtain ⟨i', h'⟩ := h (fun _ => 0) ⟨0, 0⟩ ⟨1, 0⟩ rfl (fun _ => 0)
  rw [readTick_run, readTick_run] at h'
  rcases h' with hu | hm
  · simp [isUB] at hu
  · simp [Match] at hm

end SemM

end FVM
