import FVM.Core.Effects.Contracts
import Std.Tactic.Do

/-!
# Tests of `FVM.Core.Effects.Contracts`

On `SemM String Nat Nat` (outcomes are strings, the state a number):

* **A contract as a call-site spec**: `inc x` returns `x + 1` and keeps the state; its relational
  contract, total and outcome-free, becomes a registered call-site spec for partial-correctness
  callers (`SemM.spec_of_contract_rel`), and a caller of two calls is proved by `vcgen` without
  unfolding `inc`, the state fact surviving both calls. The non-relational form
  (`SemM.spec_of_contract`) gives a caller the result alone.
* **Two contracts of one program**: the total contract of `inc 1` forces every other contract's
  postcondition at `2` (`SemM.total_forces_at`); a program that always ends in an outcome has no
  outcome-free contract (`SemM.outcome_refutes_at`).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.Contracts

open FVM

abbrev TM := SemM String Nat Nat

def inc (x : Nat) : TM Nat := pure (x + 1)

/-- No outcome, no divergence. -/
abbrev noOutT : SemM.EPost String Nat Nat := ((fun _ _ _ => False), DivPost.total)

/-- The relational contract of `inc x`: the result `x + 1`, the state kept. -/
theorem inc_contract (x : Nat) (s₀ : Nat) :
    Triple (inc x) (fun _ s _ => s = s₀ ∧ True) (fun r _ s _ => r = x + 1 ∧ s = s₀) noOutT :=
  ⟨fun _ _ _ hp => by rw [SemM.wp_eq]; simpa [inc] using hp.1⟩

/-- The contract as a call-site spec, for callers under any exception postcondition. -/
@[spec] theorem inc_call (x : Nat) (Q : Nat → SemM.Assn Nat Nat)
    (EU : String → Nat → List Nat → Prop) (D : DivPost Nat) :
    Triple (inc x) ((fun _ _ _ => True) ⊓ fun o s _ => ∀ s' h', s' = s → Q (x + 1) o s' h') Q
      (EU, D) :=
  SemM.spec_of_contract_rel (inc_contract x) Q EU D (fun _ _ _ h => False.elim h)
    (fun _ h => False.elim h)

def caller : TM Nat := do
  let a ← inc 1
  inc a

/-- `vcgen` uses `inc_call` at both calls: the state fact survives them. -/
theorem caller_spec (n : Nat) :
    ⦃ fun _ s _ => s = n ⦄ caller ⦃ fun r _ s _ => r = 3 ∧ s = n;
      ((fun _ _ _ => False), DivPost.partial) ⦄ := by
  vcgen [caller]
  all_goals grind

/-- The result of `inc x`, with no state fact. -/
theorem inc_result (x : Nat) :
    Triple (inc x) (fun _ _ _ => True) (fun r _ _ _ => r = x + 1 ∧ True) noOutT :=
  ⟨fun _ _ _ _ => by rw [SemM.wp_eq]; simp [inc]⟩

/-- The non-relational form: a total contract serves a partial-correctness caller. -/
example (x : Nat) (Q : Nat → SemM.Assn Nat Nat) :
    Triple (inc x) ((fun _ _ _ => True) ⊓ fun o _ _ => ∀ s' h', True → Q (x + 1) o s' h') Q
      ((fun _ _ _ => False), DivPost.partial) :=
  SemM.spec_of_contract (inc_result x) Q _ _ (fun _ _ _ h => False.elim h) (fun _ _ => trivial)

/-! ## Two contracts of one program -/

theorem inc_total (x : Nat) :
    Triple (inc x) (fun _ _ _ => True) (fun r _ _ _ => r = x + 1) noOutT :=
  ⟨fun _ _ _ _ => by rw [SemM.wp_eq]; simp [inc]⟩

/-- The total contract of `inc 1` forces any other contract's postcondition at `2`. -/
example (Q : Nat → Prop)
    (h₂ : Triple (inc 1) (fun _ _ _ => True) (fun r _ _ _ => Q r)
      ((fun _ _ _ => True), DivPost.partial)) : Q 2 :=
  SemM.total_forces_at Orc.zero 0 [] trivial (inc_total 1) h₂

def bad : TM Nat := throw "ub"

theorem bad_ub :
    Triple bad (fun _ _ _ => True) (fun _ _ _ _ => False)
      ((fun e _ _ => e = "ub"), DivPost.total) :=
  ⟨fun _ _ _ _ => by rw [SemM.wp_eq]; simp [bad]⟩

/-- A program that always ends in an outcome has no outcome-free contract. -/
example (Q : Nat → Prop)
    (h₂ : Triple bad (fun _ _ _ => True) (fun r _ _ _ => Q r)
      ((fun _ _ _ => False), DivPost.partial)) : False :=
  SemM.outcome_refutes_at Orc.zero 0 [] trivial bad_ub h₂

end FVM.Tests.Core.Effects.Contracts
