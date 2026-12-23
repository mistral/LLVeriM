import FVM.Libraries.FrontendKit.Check

/-!
# Tests of `FVM.Libraries.FrontendKit.Check`

The combinators on concrete checks (the first error wins, positions prefix it), and each `simp`
lemma turning a successful check into its conditions, as a checker's soundness proof uses them;
a flattened list checked chunk by chunk (`Check.allOk_flatten`).
-/

open FVM.FrontendKit

namespace FVM.Tests.FrontendKit.Check

/-- The error of a check, if any. -/
def err? (c : Check) : Option String :=
  match c with
  | .ok () => none
  | .error e => some e

#guard (req true "no").ok?
#guard err? (req false "no") == some "no"
#guard err? (fail "bad") == some "bad"
#guard (allOk ([] : List Nat) fun _ => fail "never").ok?
-- The first error is reported.
#guard err? (allOk [(0, 1), (1, 0), (2, 0)] fun (i, x) => req (x != 0) s!"zero at {i}") ==
  some "zero at 1"
-- Positions nest outermost first.
#guard err? (((fail "bad").at "inst 3").at "block 1") == some "block 1: inst 3: bad"
#guard ((req true "no").at "f").ok?

example (b c : Bool) (h : (do req b "b"; req c "c" : Check) = .ok ()) : b = true ∧ c = true := by
  simpa using h

example (xs : List Nat) (h : (allOk xs fun x => req (x < 5) "big").at "list" = .ok ()) :
    ∀ x ∈ xs, x < 5 := by
  simpa using h

example (msg : String) : fail msg ≠ .ok () := by simp

example : (pure () : Check) = .ok () := by simp

example (c : Check) (h : c.ok? = true) : c = .ok () := Check.ok?_iff.mp h

-- A flattened list checked chunk by chunk, each chunk a goal of its own.
example : (allOk [[1, 2], [3]].flatten fun x => req (x < 5) "big") = .ok () :=
  (Check.allOk_flatten [[1, 2], [3]] _).2 fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl

-- A chunk that fails makes the whole check fail.
example (h : (allOk [[1, 2], [7]].flatten fun x => req (x < 5) "big") = .ok ()) : False := by
  have := (Check.allOk_flatten _ _).1 h [7] (by simp)
  simp at this

end FVM.Tests.FrontendKit.Check
