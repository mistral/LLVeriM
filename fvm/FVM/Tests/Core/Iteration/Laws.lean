import FVM.Core.Iteration.Laws

/-!
# Tests for `FVM.Core.Iteration.Laws`

The laws, cross simulation excepted, instantiated at `Option` and at a toy monad built from
transformers with exceptions and events, `ExceptT String (StateT (List Nat) Option)` (instance
search finds
`LawfulMonad`, `CCPO`, `MonoBind`, `BindAdm`); lockstep simulation, uniformity and `iter_embed` at
the latter only. Also executions of `iter` showing a nested, a path-compressed and a sequenced
loop compute what the flat loop computes.

It also covers the base layer, which has no test modules of its own: the instances of
`FVM.Core.Order` at a reader over the toy monad built from transformers, and the prefixed-point rule
from `FVM.Core.Iter` proving a loop diverges.
-/

open Lean.Order

namespace FVM.Tests.Core.Iteration.Laws

open FVM

/-- A toy monad built from transformers, with exceptions and an event log in the state; the bottom
is `none`. -/
abbrev M := ExceptT String (StateT (List Nat) Option)

/-- Appends an event to the log. -/
def emit (n : Nat) : M Unit := modify (· ++ [n])

/-! ## Instantiation at `Option` and the toy monad built from transformers -/

section Instances
variable {S R A B C : Type}

example (c : S → Bool) (step : S → Option (S ⊕ R)) :
    iter (iter (fun s => tagBy c <$> step s)) = iter step := iter_nest c step
example (c : S → Bool) (step : S → M (S ⊕ R)) :
    iter (iter (fun s => tagBy c <$> step s)) = iter step := iter_nest c step

example (N : S → Bool) (step : S → Option (S ⊕ R)) : iter (comp N step) = iter step :=
  iter_comp N step
example (N : S → Bool) (step : S → M (S ⊕ R)) : iter (comp N step) = iter step :=
  iter_comp N step

example (f : A → Option (A ⊕ (A ⊕ B))) : iter (iter f) = iter (fun a => flat2 <$> f a) :=
  iter_codiagonal f
example (f : A → M (A ⊕ (A ⊕ B))) : iter (iter f) = iter (fun a => flat2 <$> f a) :=
  iter_codiagonal f

example (f : A → Option (A ⊕ B)) (k : B → Option C) := iter_natural f k
example (f : A → M (A ⊕ B)) (k : B → M C) := iter_natural f k

example (f : A → Option (B ⊕ C)) (g : B → Option (A ⊕ C)) (a : A) := iter_dinatural f g a
example (f : A → M (B ⊕ C)) (g : B → M (A ⊕ C)) (a : A) := iter_dinatural f g a

example (step₁ : A → Option ((A ⊕ B) ⊕ R)) (step₂ : B → Option (B ⊕ R)) (a : A) :=
  iter_seq step₁ step₂ a
example (step₁ : A → M ((A ⊕ B) ⊕ R)) (step₂ : B → M (B ⊕ R)) (a : A) :=
  iter_seq step₁ step₂ a

example (Rl : A → B → Prop) (step₁ : A → M (A ⊕ R)) (step₂ : B → M (B ⊕ R)) := iter_sim Rl step₁ step₂
example (φ : A → B) (step₁ : A → M (A ⊕ R)) (step₂ : B → M (B ⊕ R)) := iter_uniform φ step₁ step₂
example (g : B → A) (step : A → M (A ⊕ R)) (step' : B → M (B ⊕ R)) := iter_embed g step step'

end Instances

/-! ## The base layer: `FVM.Core.Order` and `FVM.Core.Iter` -/

/-- `BindAdm` and `MonoBind` resolve at a reader over the toy monad built from transformers, the
shape of a monad built from transformers with an oracle
(docs: bases, "Monads built from transformers that have every instance"). -/
example : BindAdm (ReaderT Nat M) := inferInstance
example : MonoBind (ReaderT Nat M) := inferInstance

/-- A loop that never exits. -/
def spin : Nat → Option (Nat ⊕ Nat) := fun i => some (.inl (i + 1))

/-- The prefixed-point rule (`iter_le_of_prefixed`) proves what no `#guard` can check: `spin`
diverges. The constant `none` is a prefixed point of its step, so `iter spin` is below it, and
only the bottom is below the bottom. -/
example (i : Nat) : iter spin i = none := by
  have h : iter spin ⊑ fun _ => (none : Option Nat) :=
    iter_le_of_prefixed fun _ => show (none : Option Nat) ⊑ none from PartialOrder.rel_refl
  have h' : iter spin i ⊑ none := h i
  generalize iter spin i = x at h'
  cases h' <;> rfl

/-! ## Executions over `Option` -/

/-- `for (i = 0; i < n; i++) acc += i; return acc` -/
def sumStep (n : Nat) : Nat × Nat → Option ((Nat × Nat) ⊕ Nat)
  | (i, acc) => if i < n then some (.inl (i + 1, acc + i)) else some (.inr acc)

#guard iter (sumStep 5) (0, 0) == some 10
-- nested for the grouping "odd counters stay in the inner loop" = flat
#guard iter (iter (fun s => tagBy (fun p => p.1 % 2 == 1) <$> sumStep 5 s)) (0, 0) == some 10
-- path compression over the odd counters = flat
#guard iter (comp (fun p => p.1 % 2 == 1) (sumStep 5)) (0, 0) == some 10

/-- The nested form is the flat form, as an equation on this program. -/
example (c : Nat × Nat → Bool) (n : Nat) :
    iter (iter (fun s => tagBy c <$> sumStep n s)) = iter (sumStep n) := iter_nest c _

/-- Two loops in sequence on `Nat ⊕ Nat`: count the left part up to 3, then the right part up to
5; the second never jumps back. -/
def part₁ : Nat → Option ((Nat ⊕ Nat) ⊕ Nat) := fun i =>
  if i < 3 then some (.inl (.inl (i + 1))) else some (.inl (.inr i))
def part₂ : Nat → Option (Nat ⊕ Nat) := fun j => if j < 5 then some (.inl (j + 1)) else some (.inr j)

#guard iter (seqStep part₁ part₂) (.inl 0) == some 5
#guard (iter (part1 part₁) 0 >>= kont (iter part₂)) == some 5

example : iter (seqStep part₁ part₂) (.inl 0) = (iter (part1 part₁) 0 >>= kont (iter part₂)) :=
  iter_seq part₁ part₂ 0

/-! ## Executions over the toy monad built from transformers -/

/-- What a test observes of a terminated run: events and result (`none` for an exception). -/
def observe {α : Type} (x : M α) : Option (List Nat × Option α) :=
  (x.run.run []).map fun (r, l) => (l, r.toOption)

/-- Emits the counter, throws at `bad`, exits at `n`. -/
def countStep (n bad : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  emit i
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

#guard observe (iter (countStep 3 100) 0) == some ([0, 1, 2, 3], some 3)
-- events emitted before the exception are kept
#guard observe (iter (countStep 3 2) 0) == some ([0, 1, 2], none)
-- nested = flat, at the toy monad built from transformers
#guard observe (iter (iter (fun s => tagBy (· % 2 == 0) <$> countStep 3 100 s)) 0) ==
  some ([0, 1, 2, 3], some 3)
#guard observe (iter (comp (· % 2 == 0) (countStep 3 100)) 0) == some ([0, 1, 2, 3], some 3)

end FVM.Tests.Core.Iteration.Laws
