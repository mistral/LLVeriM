import FVM.Core.Trace.Stack
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Trace.Stack`

On `M := SemT String Nat Nat` (outcomes `String`, a counter as state, events `Nat`):
* runs that emit, update the state and throw (`#guard`): events before a throw are kept;
* `SemT.wp_eq` on a concrete run, `SemT.triple_iff`, `SemT.stuck_spec`, and `vcgen` with
  `SemT.emit_spec`;
* rule 2 on `SemT`: `SemT.NoDiv` and `FrameSem.PrimsNoDiv` of a toy frame semantics.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Trace.Stack

open FVM

/-- The monad `SemT` over the trace base: outcomes `String`, a counter, events `Nat`. -/
abbrev M := SemT String Nat Nat

/-- `Except` has no `DecidableEq`: the checks compare through `Sum` (outcome left, value right). -/
def ofExcept {ε α : Type} : Except ε α → ε ⊕ α
  | .ok a => .inr a
  | .error e => .inl e

/-- A halted run from state `s`, observed: its trace, result and final state. -/
def obs {α : Type} (x : M α) (s : Nat) : Option (List Nat × (String ⊕ α) × Nat) :=
  (x.run s).toOption.map fun (l, r, s') => (l, ofExcept r, s')

/-- Emit `1`, count, emit `2`, then throw if the counter is past 5. -/
def prog : M Nat := do
  SemT.emit 1
  modify (· + 1)
  SemT.emit 2
  if (← get) > 5 then throw "big" else pure 10

#guard obs prog 0 = some ([1, 2], .inr 10, 1)
#guard obs prog 5 = some ([1, 2], .inl "big", 6)
#guard obs (SemT.emit 3 : M Unit) 0 = some ([3], .inr (), 0)
#guard obs (stuck : M Nat) 0 = none

example : M = SemB String Nat (T Nat) := rfl

/-! ## `wp` and triples -/

example (post : Nat → Nat → List Nat → Prop) (EU : String → Nat → List Nat → Prop)
    (D : DivPost Nat) : wp prog post (EU, D) 0 [7] = post 10 1 [7, 1, 2] := by
  rw [SemT.wp_eq]; rfl

example (post : Nat → Nat → List Nat → Prop) (EU : String → Nat → List Nat → Prop)
    (D : DivPost Nat) : wp prog post (EU, D) 5 [] = EU "big" 6 [1, 2] := by
  rw [SemT.wp_eq]; rfl

example (x : M Nat) (post : Nat → Nat → List Nat → Prop) (EU : String → Nat → List Nat → Prop)
    (D : DivPost Nat) (s : Nat) (h : List Nat) :
    wp x post (EU, D) s h = wp (x.run s) (fun p => pushExcept post EU p.1 p.2) D h :=
  SemT.wp_eq_run x post EU D s h

example (Q : (String → Nat → List Nat → Prop) × DivPost Nat) :
    Triple (pure 1 : M Nat) (fun _ _ => True) (fun a _ _ => a = 1) Q :=
  (SemT.triple_iff _ _ _ _).mpr fun _ _ _ => rfl

/-- Under total correctness, `stuck` has the precondition `False`. -/
example (post : Nat → Nat → List Nat → Prop) (EU : String → Nat → List Nat → Prop) :
    Triple (stuck : M Nat) (fun _ _ => False) post (EU, DivPost.total) :=
  SemT.stuck_spec post EU DivPost.total

/-- `vcgen` reads two emits through `SemT.emit_spec`. -/
example :
    ⦃ fun (_ : Nat) (h : List Nat) => h = [] ⦄ (do SemT.emit 1; SemT.emit 2 : M Unit)
    ⦃ fun _ _ h => h = [1, 2]; ((fun _ _ _ => False), DivPost.total) ⦄ := by
  vcgen
  all_goals simp_all

/-! ## Rule 2 on `SemT` -/

example : SemT.NoDiv (SemT.emit 1 : M Unit) := fun _ => ⟨_, _, rfl⟩
example : SemT.NoDiv (do modify (· + 1); SemT.emit 2; return 3 : M Nat) := fun _ => ⟨_, _, rfl⟩

/-- A toy frame semantics: a call emits its argument and returns it at once. -/
def F : FrameSem M Nat Nat Nat where
  init c := do SemT.emit c; pure c
  fstep fr := pure (.inr (.inl fr))
  resume _ r := pure (.inr r)

example : F.PrimsNoDiv :=
  ⟨fun _ _ => ⟨_, _, rfl⟩, fun _ _ => ⟨_, _, rfl⟩, fun _ _ _ => ⟨_, _, rfl⟩⟩

end FVM.Tests.Core.Trace.Stack
