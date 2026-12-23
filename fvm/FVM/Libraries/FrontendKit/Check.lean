/-!
# The checking monad

A decidable gate in front of a semantics (a well-formedness checker) is a computation that
succeeds or reports the first error found, with its position. `Check` is that computation,
`Except String Unit`, with the combinators a checker is written in (`req`, `fail`, `allOk`,
`Check.at`), its Boolean form (`Check.ok?`), and the `simp` lemmas that turn a successful check
into the conjunction of its conditions, which is how a checker's soundness proof reads it.
`Check.allOk_flatten` splits the check of a flattened list into one check per chunk.
-/

namespace FVM.FrontendKit

/-- A check: success, or the first error found. -/
abbrev Check := Except String Unit

/-- Require a condition. -/
def req (b : Bool) (msg : String) : Check := if b then pure () else .error msg

/-- Fail with a message. -/
def fail (msg : String) : Check := .error msg

/-- Check every element of a list, stopping at the first error. -/
def allOk {α : Type _} (xs : List α) (f : α → Check) : Check := xs.forM f

/-- Prefix an error with its position. -/
def Check.at (pos : String) (c : Check) : Check := c.mapError (pos ++ ": " ++ ·)

namespace Check

/-- `pure ()` is success. -/
@[simp] theorem pure_eq_ok : (pure () : Check) = .ok () := rfl

/-- `req b msg` succeeds exactly when `b` holds. -/
@[simp] theorem req_eq_ok {b : Bool} {msg : String} : req b msg = .ok () ↔ b = true := by
  unfold req; cases b <;> simp

/-- `fail msg` never succeeds. -/
@[simp] theorem fail_ne_ok {msg : String} : fail msg = .ok () ↔ False := by
  simp [fail]

/-- A sequence of checks succeeds exactly when both succeed. -/
@[simp] theorem bind_eq_ok {c : Check} {f : Unit → Check} :
    c >>= f = .ok () ↔ c = .ok () ∧ f () = .ok () := by
  cases c <;> simp [bind, Except.bind]

/-- A positioned check succeeds exactly when the check does. -/
@[simp] theorem at_eq_ok {pos : String} {c : Check} : c.at pos = .ok () ↔ c = .ok () := by
  cases c <;> simp [Check.at, Except.mapError]

/-- `allOk xs f` succeeds exactly when `f` succeeds on every element. -/
@[simp] theorem allOk_eq_ok {α : Type _} {xs : List α} {f : α → Check} :
    allOk xs f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [allOk]
  | cons x xs ih => simp [allOk, List.forM_cons, ← ih] at *

/-- **A flattened list, chunk by chunk**: checking a flattened list succeeds exactly when checking
each chunk succeeds. Provisional: a release may change this lemma without an alias
(`CONTRIBUTING.md`, "Stability tiers"). A proof file can so decide a long list's check one chunk at
a time, each chunk a goal of its own. -/
theorem allOk_flatten {α : Type _} (chunks : List (List α)) (f : α → Check) :
    allOk chunks.flatten f = .ok () ↔ ∀ c ∈ chunks, allOk c f = .ok () := by
  simp only [allOk_eq_ok, List.mem_flatten]
  constructor
  · intro h c hc x hx
    exact h x ⟨c, hc, hx⟩
  · rintro h x ⟨c, hc, hx⟩
    exact h c hc x hx

end Check

/-- The Boolean form of a check. -/
def Check.ok? (c : Check) : Bool := c matches .ok ()

/-- The Boolean form is `true` exactly when the check succeeds. -/
theorem Check.ok?_iff {c : Check} : c.ok? = true ↔ c = .ok () := by
  cases c <;> simp [Check.ok?]

end FVM.FrontendKit
