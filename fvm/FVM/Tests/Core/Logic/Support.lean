import Lean
import FVM.Core.Logic

/-!
# Shared support for the program-logic tests

* `vcs_eq n` — a tactic that fails unless exactly `n` goals are open, used right after `vcgen` to
  check how many verification conditions it emitted, one per edge
  (docs: program-logic layer, "Jumps as exceptions");
* the stand-in monad `SM := ReaderT (Nat → Nat) (ExceptT Out (StateT St Option))`, an instance of
  the monad built from transformers `ReaderT ρ (ExceptT ε (StateT σ Option))`, with an oracle read
  and a store.
-/

open Lean Elab Tactic in
/-- `vcs_eq n`: fail unless exactly `n` goals are open. -/
elab "vcs_eq " n:num : tactic => do
  let gs ← getGoals
  unless gs.length = n.getNat do
    throwError "expected {n.getNat} verification conditions, got {gs.length}"

namespace FVM.Tests.Core.Logic

/-- Outcomes of the stand-in monad. -/
inductive Out where
  | ub
  | ill
  deriving DecidableEq, Repr

/-- State of the stand-in monad: a memory and an oracle counter. -/
structure St where
  mem : Nat → Nat
  tick : Nat

/-- The oracle of the stand-in monad. -/
abbrev Rd := Nat → Nat

/-- The monad `ReaderT ρ (ExceptT ε (StateT σ Option))` with reader values in `Rd`, the outcomes
`Out` and the state `St`. -/
abbrev SM := ReaderT Rd (ExceptT Out (StateT St Option))

/-- Assertions over `SM`: oracle and state. -/
abbrev Assn := Rd → St → Prop

/-- Exception postconditions of `SM`: per outcome, and on divergence. -/
abbrev EP := (Out → St → Prop) × (Unit → Prop)

/-- Partial correctness and UB-freedom: no outcome, divergence allowed. -/
abbrev partialEP : EP := (fun _ _ => False, fun _ => True)

/-- Total correctness and UB-freedom: no outcome, no divergence. -/
abbrev totalEP : EP := (fun _ _ => False, fun _ => False)

/-- An oracle read: the next internal choice. -/
def choose : SM Nat := do
  let o ← read
  let s ← get
  set { s with tick := s.tick + 1 }
  pure (o s.tick)

/-- A store to memory. -/
def store (a v : Nat) : SM Unit :=
  modify fun s => { s with mem := fun x => if x = a then v else s.mem x }

/-- What a test observes of a run from the zero oracle and an empty state. -/
def observe {α : Type} (x : SM α) : Option (Option α) :=
  ((x fun _ => 0).run ⟨fun _ => 0, 0⟩).map fun
    | (.ok a, _) => some a
    | (.error _, _) => none

end FVM.Tests.Core.Logic
