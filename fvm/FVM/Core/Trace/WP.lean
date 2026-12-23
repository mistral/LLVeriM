import Std.WP
import FVM.Core.IterMorph
import FVM.Core.Trace.T
import FVM.Core.Trace.Hist

/-!
# The program logic of `T`: `WPMonad` and the divergence postcondition

`T E` is a `Std.WP` monad with assertions `List E → Prop` (they read the events emitted before the
run, the *history*) and exception postcondition `Str E → Prop`, the **divergence postcondition**:
what a diverging run must satisfy, as a predicate on its whole trace, history followed by
everything the run emitted (possibly infinitely many events)
(docs: bases, "Weakest preconditions on the trace base"):

```
wp (ret l a) post D h = post a (h ++ l)
wp (div s)   post D h = D (Str.prepend h s)
```

For `wp`, the history behaves like a state that only grows. Partial and total correctness, eventful
divergence and an event predicate on every event are four choices of one divergence postcondition
`D` (docs: bases, "Four divergence postconditions"):

| `D`                | asks of a diverging run | admissible                                |
|--------------------|-------------------------|-------------------------------------------|
| `DivPost.partial`  | nothing                 | yes, `adm_wp_partial`                     |
| `DivPost.total`    | that there is none      | no, `not_adm_wp_total`                    |
| `DivPost.eventful` | every index known       | no, `not_adm_wp_eventful`                 |
| `DivPost.always G` | every event meets `G`   | if the history meets `G`, `adm_wp_always` |

For a trace without gaps, every index known means infinitely many events.

Admissibility decides the proof method: an admissible postcondition is proved by fixpoint
induction, a non-admissible one needs a measure
(docs: bases, "Admissibility decides the proof method").

A divergence postcondition constrains **diverging runs only**. For every event of the *whole* run
to meet `G`, whether the run halts, throws or diverges, the final history must meet it too:
`safePost G post` with divergence postcondition `DivPost.always G` (`T.wp_safe_iff`, on `T`; on a
monad built from transformers over `T` the outcome postcondition must also ask `SafeHist G` of the
history at the throw).

`D` must see the history and the new events together: with a postcondition `D h s` taking them
separately, `bind_le_wp_bind` fails, because `D (h ++ l) s` and `D h (prepend l s)` differ.

**Credits.** Partial and total correctness as a choice of the divergence postcondition follow Loom
(docs: credits, "The program-logic layer"). The split of divergence postconditions into those
that fixpoint induction proves and those that need a measure follows Alpern and Schneider's split
of trace properties (docs: credits, "The trace layer"). One divergence postcondition on the whole
trace, choosing among these four, is FVM's own (docs: credits, "Original to FVM").
-/

open Lean.Order Std.WP

namespace FVM

/-- A divergence postcondition: a predicate on the whole trace of a diverging run. -/
abbrev DivPost (E : Type) := Str E → Prop

namespace DivPost

variable {E : Type}

/-- Partial correctness: a diverging run satisfies every specification. -/
abbrev «partial» : DivPost E := fun _ => True

/-- Total correctness: no run diverges. -/
abbrev total : DivPost E := fun _ => False

/-- **Eventful divergence**: every index of the trace of a diverging run is known. For a trace
without gaps, the run emits infinitely many events and never becomes silent forever, which is the
absence of silent divergence (`TStep.ReachesSilentDiv`); the per-activation form is
`TStep.ActSilentDiv`. -/
def eventful : DivPost E := fun s => ∀ n, s n ≠ none

/-- Every event of the whole trace **of a diverging run** meets the event predicate `G` at its
index. It says nothing about runs that halt; for every run, pair it with `T.safePost`. -/
def always (G : Nat → E → Prop) : DivPost E := fun s => ∀ n e, s n = some e → G n e

@[simp] theorem partial_apply (s : Str E) : DivPost.partial s = True := rfl
@[simp] theorem total_apply (s : Str E) : DivPost.total s = False := rfl

/-- Every index of the trace is known after a finite history exactly when every index of the
run's own stream is. -/
theorem eventful_prepend (h : List E) (s : Str E) :
    eventful (Str.prepend h s) ↔ eventful s := by
  constructor
  · intro hp n hn
    apply hp (n + h.length)
    rw [Str.prepend_apply_of_le (by omega), Nat.add_sub_cancel]; exact hn
  · intro hp n hn
    by_cases hlt : n < h.length
    · rw [Str.prepend_apply_of_lt hlt] at hn; simp at hn; omega
    · rw [Str.prepend_apply_of_le (Nat.le_of_not_lt hlt)] at hn; exact hp _ hn

theorem not_eventful_ofList (l : List E) : ¬ eventful (Str.ofList l) := fun h =>
  h l.length (by simp [Str.ofList_apply])

end DivPost

namespace SafeHist

variable {E : Type} {G : Nat → E → Prop}

/-- `SafeHist` of a history is `DivPost.always` of its stream. -/
theorem iff_always (h : List E) : SafeHist G h ↔ DivPost.always G (Str.ofList h) := by
  simp only [SafeHist, DivPost.always, Str.ofList_apply]

/-- `SafeHist` of a history extended by a finite trace `l` is `DivPost.always` of the history
followed by the stream of `l`. -/
theorem append_iff_always (h l : List E) :
    SafeHist G (h ++ l) ↔ DivPost.always G (Str.prepend h (Str.ofList l)) := by
  rw [iff_always, Str.ofList, Str.ofList, Str.prepend_append]

end SafeHist

namespace T

variable {E α β : Type}

/-- The `wp` of `T`: a run that halted applies the postcondition to the extended history, a
diverging run applies the divergence postcondition to its whole trace. -/
instance instWP : WP (T E α) α (List E → Prop) (DivPost E) where
  wpTrans x := ⟨fun post D h => match x with
    | ret l a => post a (h ++ l)
    | div s => D (Str.prepend h s)⟩
  wp_trans_monotone x := fun _ _ _ _ hD hpost h => by
    cases x with
    | ret l a => exact hpost a (h ++ l)
    | div s => exact hD _

@[simp] theorem wp_ret (l : List E) (a : α) (post : α → List E → Prop) (D : DivPost E)
    (h : List E) : wp (ret l a) post D h = post a (h ++ l) := rfl

@[simp] theorem wp_div (s : Str E) (post : α → List E → Prop) (D : DivPost E) (h : List E) :
    wp (div s : T E α) post D h = D (Str.prepend h s) := rfl

/-- `wp` on `T` by cases, in one equation: rewrite with it to case-split a goal on the run
itself (`wp_ret`/`wp_div` are the per-constructor `simp` forms). -/
theorem wp_eq (x : T E α) (post : α → List E → Prop) (D : DivPost E) (h : List E) :
    wp x post D h = match x with
      | ret l a => post a (h ++ l)
      | div s => D (Str.prepend h s) := by
  cases x <;> rfl

theorem wp_prepend (l : List E) (x : T E α) (post : α → List E → Prop) (D : DivPost E)
    (h : List E) : wp (prepend l x) post D h = wp x post D (h ++ l) := by
  cases x <;> simp

instance instWPMonad : WPMonad (T E) (List E → Prop) (DivPost E) where
  toWP _ := inferInstance
  pure_le_wp_pure a post D := fun h hp => by
    show post a (h ++ [])
    simpa using hp
  bind_le_wp_bind x f post D := fun h => by
    cases x with
    | ret l a =>
      show wp (f a) post D (h ++ l) → wp (prepend l (f a)) post D h
      rw [wp_prepend]; exact id
    | div s => exact id

/-- Provisional: `emit e` appends `e` to the history. Registered for `vcgen`. -/
@[spec] theorem emit_spec (e : E) (post : Unit → List E → Prop) (D : DivPost E) :
    Triple (emit e) (fun h => post () (h ++ [e])) post D :=
  ⟨fun _ hp => hp⟩

/-- Provisional: a run that halted appends its trace to the history. Registered for `vcgen`: a step
written as `ret l x` gets its VC directly. The step of an event step is one once `TStep.toT` is
unfolded (`vcgen [TStep.toT]`). -/
@[spec] theorem ret_spec (l : List E) (a : α) (post : α → List E → Prop) (D : DivPost E) :
    Triple (ret l a) (fun h => post a (h ++ l)) post D :=
  ⟨fun _ hp => hp⟩

/-! ## An event predicate on every event of every run -/

/-- The final history meets `G`, and `post` holds. With divergence postcondition
`DivPost.always G`, every event of every run meets `G` (`wp_safe_iff`). -/
def safePost (G : Nat → E → Prop) (post : α → List E → Prop) : α → List E → Prop :=
  fun a h => SafeHist G h ∧ post a h

@[simp] theorem safePost_apply (G : Nat → E → Prop) (post : α → List E → Prop) (a : α)
    (h : List E) : safePost G post a h = (SafeHist G h ∧ post a h) := rfl

/-- **An event predicate on every event of every run**: the `wp` of `safePost G post` with
divergence postcondition `always G` says that every event of the history followed by the run meets
`G`, and that `post` holds if the run halts. -/
theorem wp_safe_iff (x : T E α) (G : Nat → E → Prop) (post : α → List E → Prop) (h : List E) :
    wp x (safePost G post) (DivPost.always G) h ↔
      DivPost.always G (Str.prepend h x.events) ∧ ∀ l a, x = ret l a → post a (h ++ l) := by
  cases x with
  | ret l a =>
    simp only [wp_ret, safePost_apply, events_ret, ret.injEq, ← SafeHist.append_iff_always]
    constructor
    · rintro ⟨hs, hp⟩; exact ⟨hs, by rintro _ _ ⟨rfl, rfl⟩; exact hp⟩
    · rintro ⟨hs, hp⟩; exact ⟨hs, hp l a ⟨rfl, rfl⟩⟩
  | div s => simp

/-! ## Admissibility -/

/-- **Admissibility of `wp` on `T`.** A `wp` statement is admissible in the program as soon as its
divergence postcondition, read after the history `h`, is admissible on streams: a chain's
supremum is one of its elements or the `div` of the supremum of their streams. -/
theorem adm_wp (post : α → List E → Prop) (D : DivPost E) (h : List E)
    (hD : admissible (fun s => D (Str.prepend h s))) :
    admissible (fun x : T E α => wp x post D h) :=
  adm_of_adm_div _ hD

/-- Partial correctness is admissible on `T`: fixpoint induction proves it. -/
theorem adm_wp_partial (post : α → List E → Prop) (h : List E) :
    admissible (fun x : T E α => wp x post DivPost.partial h) :=
  adm_of_div _ fun _ => trivial

/-- `DivPost.always G`, after a history that meets `G`, is admissible on streams: an event of the
supremum of a chain is an event of one of its elements. -/
theorem adm_always_prepend (G : Nat → E → Prop) (h : List E) (hh : SafeHist G h) :
    admissible (fun s => DivPost.always G (Str.prepend h s)) := by
  intro c hc hall n e hn
  rw [Str.prepend_apply] at hn
  split at hn
  · exact hh n e hn
  · next hlt =>
    obtain ⟨s, hs, hsn⟩ := Str.csup_eq_some hc hn
    exact hall s hs n e (by rw [Str.prepend_apply_of_le (Nat.le_of_not_lt hlt)]; exact hsn)

/-- `DivPost.always G` is admissible on `T`, provided the history already meets `G`. -/
theorem adm_wp_always (post : α → List E → Prop) (G : Nat → E → Prop) (h : List E)
    (hh : SafeHist G h) :
    admissible (fun x : T E α => wp x post (DivPost.always G) h) :=
  adm_wp _ _ _ (adm_always_prepend G h hh)

/-- The bottom meets no total `wp`, after any history: total correctness is not admissible, it
needs a measure. -/
theorem not_wp_bot_total (post : α → List E → Prop) (h : List E) :
    ¬ wp (div Str.empty : T E α) post DivPost.total h := id

theorem not_adm_wp_total (post : α → List E → Prop) (h : List E) :
    ¬ admissible (fun x : T E α => wp x post DivPost.total h) :=
  not_admissible_of_not_bot (by rw [bot_eq]; exact not_wp_bot_total post h)

/-- Eventful divergence (every index known) is not admissible: the bottom is the silent
`div Str.empty`, whose trace after a history `h` is `Str.ofList h`, with index `h.length` unknown.
It needs a measure (`TStep.wp_eventful_of_measure`). -/
theorem not_adm_wp_eventful (post : α → List E → Prop) (h : List E) :
    ¬ admissible (fun x : T E α => wp x post DivPost.eventful h) :=
  not_admissible_of_not_bot (by
    rw [bot_eq, wp_div]
    exact DivPost.not_eventful_ofList h)

end T

end FVM
