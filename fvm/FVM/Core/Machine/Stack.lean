import Std.WP
import FVM.Core.Iteration.Fuel

/-!
# The monad `SemB` over a base, without a reader

```
SemB ε σ B := ExceptT ε (StateT σ B)
--            outcomes     state     base (`Option`, `LogBase Ev`, ...)
```

The monad of a language semantics. An outcome, a way a run stops without a result other than
running forever (an overflow, a trap), is an exception that keeps the state, over a base that
says how runs end (`Option`: a result or none) and what they record (an event log, a trace). A
semantics may also put a reader around `SemB`, and most theorems about its runs hold at one fixed
reader value; most of those do not depend on the base either. Stating them on `SemB` with a
generic base `B` lets them live in the machine layer, under every choice of base, and a reader
around it is removed by the bridges listed next ("fix the reader, then apply").

This module holds the run of `SemB` and its equations (`SemB.run_pure`, `run_throw`, `run_bind`,
`run_map`, `run_stuck`), the step of a loop on pairs (`route`, `SemB.cstep`) and its adequacy
`SemB.run_iter` (fixing the state commutes with `iter`), admissibility through the run
(`SemB.adm_run`), and the bridges that move a reader out of a statement at one reader value:
`ReaderT.run_iterFuel` (with `ReaderT.run_iter`, `FVM.IterMorph`) and
`ReaderT.triple_run_iff` (a triple over a reader is a triple at every reader value). It does not
depend on frame semantics.

**Credits.** A semantics in a monad built from transformers follows Moggi (1991) and Liang, Hudak
and Jones (1995) (docs: credits, "The base and iteration layers"). That the order of the
transformers can change the meaning of a program comes from Liang, Hudak and Jones (1995); `SemB`
puts the outcomes outside the state so that an outcome keeps the state at the throw
(docs: credits, "The machine layer").
-/

open Lean.Order Std.WP

namespace FVM

/-- The monad of a language semantics over a base `B`: exceptions outside the state, so an outcome
keeps the state at the throw. Reducible, so every instance of the transformers applies. -/
abbrev SemB (ε σ : Type) (B : Type → Type) := ExceptT ε (StateT σ B)

/-! ## The step of a loop on pairs -/

section Config
variable {ε σ S R : Type}

/-- Route a step's result: continue with the new pair of a loop state and a state, or end with the
outcome; an exception is a final result that keeps the state. The step of a loop on pairs splits
on its result through this function only. -/
def route : Except ε (S ⊕ R) × σ → (S × σ) ⊕ (Except ε R × σ)
  | (.ok (.inl s), s') => .inl (s, s')
  | (.ok (.inr r), s') => .inr (.ok r, s')
  | (.error e, s') => .inr (.error e, s')

end Config

namespace SemB

variable {ε σ : Type} {B : Type → Type} {α β : Type}

/-- The run from a state: a run of the base, ending with the result or outcome and the state. -/
def run [Monad B] (x : SemB ε σ B α) (s : σ) : B (Except ε α × σ) := ExceptT.run x s

section
variable [Monad B]

@[simp] theorem run_pure (a : α) (s : σ) : (pure a : SemB ε σ B α).run s = pure (.ok a, s) := rfl

@[simp] theorem run_throw (e : ε) (s : σ) :
    (throw e : SemB ε σ B α).run s = pure (.error e, s) := rfl

/-- The run of a `bind`: the first run, then the continuation from its state unless it threw. -/
theorem run_bind (x : SemB ε σ B α) (f : α → SemB ε σ B β) (s : σ) :
    (x >>= f).run s = (x.run s >>= fun p => match p with
      | (.ok a, s') => (f a).run s'
      | (.error e, s') => pure (.error e, s')) := by
  show (x s >>= fun p => ExceptT.bindCont f p.1 p.2) = _
  congr 1; funext p; obtain ⟨r, s'⟩ := p; cases r <;> rfl

/-- The run of a `map` maps the result, not the outcome. -/
theorem run_map [LawfulMonad B] (g : α → β) (x : SemB ε σ B α) (s : σ) :
    (g <$> x).run s = (fun p => (p.1.map g, p.2)) <$> x.run s := by
  rw [← bind_pure_comp, run_bind, map_eq_pure_bind]
  congr 1; funext p; obtain ⟨r, s'⟩ := p; cases r <;> rfl

/-- The step of a loop on pairs: a pair is a loop state with the state, and the step is a run of
the base from that state. -/
def cstep {S R : Type} (step : S → SemB ε σ B (S ⊕ R)) (p : S × σ) :
    B ((S × σ) ⊕ (Except ε R × σ)) :=
  route <$> (step p.1).run p.2

end

/-- `stuck` runs to `stuck` on the base, from every state. -/
@[simp] theorem run_stuck [Monad B] [∀ α, CCPO (B α)] [Stuck B] (s : σ) :
    (stuck : SemB ε σ B α).run s = stuck := rfl

/-- **Fixing the state commutes with `iter`**, on every base: the run of a loop is the least
fixpoint of its step on pairs. By the prefixed-point rule both ways. -/
theorem run_iter [Monad B] [LawfulMonad B] [∀ α, CCPO (B α)] [MonoBind B] {S R : Type}
    (step : S → SemB ε σ B (S ⊕ R)) (s : S) (s₀ : σ) :
    (iter step s).run s₀ = iter (cstep step) (s, s₀) := by
  have h₁ : iter step ⊑ fun s => (fun s₀ => iter (cstep step) (s, s₀) : SemB ε σ B R) := by
    refine iter_le_of_prefixed fun s => PartialOrder.rel_of_eq ?_
    funext s₀
    show (step s >>= kont _).run s₀ = _
    rw [run_bind, iter_unfold (cstep step)]
    simp only [cstep, bind_map_left]
    congr 1; funext p; obtain ⟨r, s'⟩ := p
    rcases r with e | s'' | r <;> rfl
  have h₂ : iter (cstep step) ⊑ fun p => (iter step p.1).run p.2 := by
    refine iter_le_of_prefixed fun ⟨s, s₀⟩ => PartialOrder.rel_of_eq ?_
    show _ = (iter step s).run s₀
    rw [iter_unfold step s, run_bind]
    simp only [cstep, bind_map_left]
    congr 1; funext p; obtain ⟨r, s'⟩ := p
    rcases r with e | s'' | r <;> rfl
  exact PartialOrder.rel_antisymm (h₁ s s₀) (h₂ (s, s₀))

/-- A predicate of the run from one state is admissible on `SemB` when it is on the base: the
order of `SemB` is pointwise in the state. -/
theorem adm_run [Monad B] [∀ α, CCPO (B α)] {Q : B (Except ε α × σ) → Prop} (hQ : admissible Q)
    (s : σ) : admissible (fun x : SemB ε σ B α => Q (x.run s)) :=
  admissible_apply (β := fun _ : σ => B (Except ε α × σ)) (fun _ z => Q z) s hQ

end SemB

/-! ## Fixing a reader -/

/-- **Fixing the reader commutes with fuel**: the companion of `ReaderT.run_iter`, so bounded
checks over a reader are bounded checks at each reader value. -/
theorem _root_.ReaderT.run_iterFuel {ρ : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m]
    [Stuck m] {S R : Type} (step : S → ReaderT ρ m (S ⊕ R)) (r : ρ) :
    ∀ k s, (iterFuel step k s).run r = iterFuel (fun s => (step s).run r) k s
  | 0, _ => rfl
  | k + 1, s => by
    rw [iterFuel_succ, iterFuel_succ]
    show (step s).run r >>= (fun x => (kont (iterFuel step k) x).run r) = _
    congr 1; funext x; cases x
    · exact ReaderT.run_iterFuel step r k _
    · rfl

/-- **A triple over a reader is a triple at every reader value**: the `wp` of `ReaderT` is
pointwise, so a triple over a reader (which quantifies over the reader value, an oracle for
instance) moves to the monad inside it at one value. -/
theorem _root_.ReaderT.triple_run_iff {ρ α : Type} {m : Type → Type} [Monad m] {Pred EPred : Type}
    [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] (x : ReaderT ρ m α)
    (pre : ρ → Pred) (post : α → ρ → Pred) (Q : EPred) :
    Triple x pre post Q ↔ ∀ r, Triple (x.run r) (pre r) (fun a => post a r) Q :=
  ⟨fun h r => ⟨h.le_wp r⟩, fun h => ⟨fun r => (h r).le_wp⟩⟩

end FVM
