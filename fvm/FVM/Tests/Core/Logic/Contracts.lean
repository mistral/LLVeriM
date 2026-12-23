import FVM.Tests.Core.Logic.Calls
import FVM.Tests.Core.Logic.Jumps
import FVM.Core.Logic.Measure

/-!
# Tests of `FVM.Core.Logic.Contracts`

On the stand-in monad `SM` of the program-logic tests and the programs of
`FVM.Tests.Core.Logic.Calls`:

* **A specification read off an equation**: `twice x` equals `pure (x + x)`, so its spec is the
  `wp` of `pure (x + x)`, proved by `vcgen` without unfolding `twice` (`triple_of_eq_wp`).
* **Contracts indexed by a ghost**: `tri` keeps the state, a contract indexed by the caller's state
  `s₀` proved by one fixpoint induction (`rec_partial_ghost`), the induction hypothesis taken by
  hand at the caller's ghost for the recursive call; the same in total correctness
  (`rec_total_ghost`), the measure on the call alone, and at its well-founded form
  (`rec_total_ghost_wf`) with a measure that also reads the ghost, both passing the induction
  hypothesis itself to `vcgen`, which finds the ghost at the call.
* **A measure in the state, and a ghost that changes at the call**: `down` counts a counter in
  memory down by one call per round. With a measure that reads the counter (`rec_total_variant`),
  `vcgen [ih]` leaves the decrease from the state at each call; with contracts indexed by the
  counter at entry (`rec_total_ghost`), `vcgen [ih]` finds the callee's ghost from its
  precondition at the call. `down2` lowers the counter by two under the contract
  `s.mem 0 = 2 * g`, an equation that does not unify with the state at the call: the proof passes
  the induction hypothesis at the callee's ghost, `vcgen [ih u (g - 1)]`. A caller sets the
  counter from the oracle: recursion on a choice.
* **A CFG from its entry**: the diamond CFG from a caller's precondition that only implies the cut
  at the entry jump, in partial and in total correctness (`runBM_partial_entry`,
  `runBM_total_entry`, and `runBM_total_entry_wf` at `Nat`'s `<`), one `vcgen` per block; the
  counting loop of `FVM.Tests.Core.Logic.Jumps`, whose counter is in the state, from a precondition
  that gives its cut map at some index (`runBM_total_entry_ghost_wf`).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Logic.Contracts

open FVM FVM.Tests.Core.Logic FVM.Tests.Core.Logic.Calls

/-! ## A specification read off an equation -/

def twice (x : Nat) : SM Nat := do
  let a ← pure x
  pure (a + a)

theorem twice_eq (x : Nat) : twice x = pure (x + x) := by
  simp [twice]

theorem twice_spec (x : Nat) :
    ⦃ fun _ _ => True ⦄ twice x ⦃ fun r _ _ => r = 2 * x; partialEP ⦄ := by
  have h : ⦃ fun _ _ => True ⦄ (pure (x + x) : SM Nat) ⦃ fun r _ _ => r = 2 * x; partialEP ⦄ := by
    vcgen
    all_goals grind
  exact triple_of_eq_wp (twice_eq x) h.le_wp

/-- The self-specification. -/
example (x : SM Nat) (Q : Nat → Assn) (E : EP) : Triple x (wp x Q E) Q E := triple_wp x Q E

/-! ## Contracts indexed by a ghost -/

/-- `tri` keeps the state: the contract is indexed by the caller's state `s₀`. The induction
hypothesis taken by hand at that ghost, the form that the total proofs below need not write. -/
theorem tri_frame :
    ∀ n (s₀ : St), ⦃ fun _ s => s = s₀ ⦄ tri n
      ⦃ fun r _ s => s = s₀ ∧ 2 * r = n * (n + 1); partialEP ⦄ := by
  refine rec_partial_ghost tri.fixpoint_induct _ _ (fun _ _ _ _ _ => trivial) ?_
  intro call ih n s₀
  have ih' := fun c => ih c s₀
  vcgen [triBody, ih'] invariants
  | inv1 => fun j _ s => triCut n j ∧ s = s₀
  all_goals grind [triCut, tri_arith]

/-- The same in total correctness: the measure is the call (`rec_total_ghost`), so the recursive
call, at the same ghost, leaves the decrease `n - 1 < n`. -/
theorem tri_frame_total :
    ∀ n (s₀ : St), ⦃ fun _ s => s = s₀ ⦄ tri n
      ⦃ fun r _ s => s = s₀ ∧ 2 * r = n * (n + 1); totalEP ⦄ := by
  refine rec_total_ghost (F := fun g n => runBM (triBody g) (0, n)) tri.eq_1 _ _ (fun n _ => n) ?_
  intro n s₀ ih
  vcgen [triBody, ih, Spec.runBM_total] invariants
  | inv1 => fun j _ s => triCut n j ∧ s = s₀
  | inv2 => fun j => if j.1 = 0 then 1 else 0
  all_goals grind [triCut, tri_arith]

/-- The well-founded form at the lexicographic order, with a measure that reads the ghost too: the
call first, then the oracle counter of the caller's state, which the call keeps. -/
theorem tri_frame_total_wf :
    ∀ n (s₀ : St), ⦃ fun _ s => s = s₀ ⦄ tri n
      ⦃ fun r _ s => s = s₀ ∧ 2 * r = n * (n + 1); totalEP ⦄ := by
  refine rec_total_ghost_wf (rel := Measure.lexNat.rel) Measure.lexNat_wf
    (F := fun g n => runBM (triBody g) (0, n)) tri.eq_1 _ _ (fun n s₀ => (n, s₀.tick)) ?_
  intro n s₀ ih
  vcgen [triBody, ih, Spec.runBM_total] invariants
  | inv1 => fun j _ s => triCut n j ∧ s = s₀
  | inv2 => fun j => if j.1 = 0 then 1 else 0
  all_goals grind [triCut, tri_arith, Measure.lexNat_rel_iff]

/-! ## A measure in the state, and a ghost that changes at the call -/

/-- Count the counter in memory down to `0`, one call per round, and return the number of rounds:
the call carries nothing, so no measure on calls decreases. -/
def down (u : Unit) : SM Nat := do
  let i ← Jumps.load 0
  if i = 0 then pure 0 else do
    store 0 (i - 1)
    let r ← down u
    pure (r + 1)
partial_fixpoint

#guard observe (do store 0 3; down ()) == some (some 3)

/-- `down`'s body, its recursive call made through `g`. -/
def downBody (g : Unit → SM Nat) (u : Unit) : SM Nat := do
  let i ← Jumps.load 0
  if i = 0 then pure 0 else do
    store 0 (i - 1)
    let r ← g u
    pure (r + 1)

/-- With a measure that reads the counter at each call (`rec_total_variant`): the induction
hypothesis, passed to `vcgen`, leaves the decrease from the state at the call, and `grind` closes
every VC. -/
theorem down_total_variant :
    ∀ u, ⦃ fun _ _ => True ⦄ down u ⦃ fun _ _ s => s.mem 0 = 0; totalEP ⦄ := by
  refine rec_total_variant (F := downBody) down.eq_def _ _
    (.ofMeasure fun (_ : Unit) (_ : Rd) (s : St) => s.mem 0) ?_
  intro u n ih
  vcgen [downBody, ih, Jumps.load, store]
  all_goals grind

/-- Contracts indexed by the counter at entry, the ghost, which the call lowers by one
(`rec_total_ghost`, the ghost as the measure): `vcgen [ih]` finds the callee's ghost from the
equation in its precondition at the call, so the ghost that changes at the call needs no
instantiation by hand. -/
theorem down_ghost :
    ∀ u (g : Nat), ⦃ fun _ s => s.mem 0 = g ⦄ down u
      ⦃ fun r _ s => r = g ∧ s.mem 0 = 0; totalEP ⦄ := by
  refine rec_total_ghost (F := downBody) down.eq_def _ _ (fun _ g => g) ?_
  intro u g ih
  vcgen [downBody, ih, Jumps.load, store]
  all_goals grind

/-- Count the counter in memory down by two per call, to `0` or `1`. -/
def down2 (u : Unit) : SM Nat := do
  let i ← Jumps.load 0
  if i < 2 then pure 0 else do
    store 0 (i - 2)
    let r ← down2 u
    pure (r + 1)
partial_fixpoint

#guard observe (do store 0 6; down2 ()) == some (some 3)

/-- The contract at an even counter, its half the ghost: at the call, the callee's precondition
`s.mem 0 = 2 * g'` does not unify with the state there, so the proof passes the induction
hypothesis at the callee's ghost, `ih u (g - 1)`, and `grind` closes the rest. -/
theorem down2_ghost :
    ∀ u (g : Nat), ⦃ fun _ s => s.mem 0 = 2 * g ⦄ down2 u
      ⦃ fun _ _ s => s.mem 0 = 0; totalEP ⦄ := by
  refine rec_total_ghost (F := fun g u => do
    let i ← Jumps.load 0
    if i < 2 then pure 0 else do
      store 0 (i - 2)
      let r ← g u
      pure (r + 1)) down2.eq_def _ _ (fun _ g => g) ?_
  intro u g ih
  vcgen [ih u (g - 1), Jumps.load, store]
  all_goals grind

/-- Recursion on a choice: the oracle sets the counter, and the recursion ends whatever it
answers, with the counter spent and, by the ghost contract taken at the chosen value, as many
rounds as the answer. -/
example : ⦃ fun _ _ => True ⦄ (do store 0 (← choose); down ())
    ⦃ fun _ _ s => s.mem 0 = 0; totalEP ⦄ := by
  vcgen [down_total_variant, choose, store]
  all_goals grind

example : ⦃ fun _ _ => True ⦄ (do let x ← choose; store 0 x; let r ← down (); pure (r, x))
    ⦃ fun p _ _ => p.1 = p.2; totalEP ⦄ := by
  vcgen [down_ghost, choose, store]
  all_goals grind

/-! ## A CFG from its entry -/

/-- The diamond from a precondition on the state: the cut at the entry does not mention it. -/
example (x₀ : Nat) (s₀ : St) :
    ⦃ fun _ s => s = s₀ ⦄ runBM diamond (0, x₀) ⦃ fun r _ _ => r = f x₀; partialEP ⦄ := by
  refine runBM_partial_entry (fun j _ _ => diamondCut x₀ j) (0, x₀) (fun _ _ _ => rfl)
    (fun _ _ _ _ => trivial) ?_
  rintro ⟨_ | _ | _ | _ | k, x⟩ <;> vcgen [diamond] <;> grind [diamondCut, f]

/-- The same in total correctness, with a measure on block labels that every jump decreases. -/
example (x₀ : Nat) (s₀ : St) :
    ⦃ fun _ s => s = s₀ ⦄ runBM diamond (0, x₀) ⦃ fun r _ _ => r = f x₀; totalEP ⦄ := by
  refine runBM_total_entry (fun j _ _ => diamondCut x₀ j) (fun j => 3 - j.1) (0, x₀)
    (fun _ _ _ => rfl) ?_
  rintro ⟨_ | _ | _ | _ | k, x⟩ <;> vcgen [diamond] <;> grind [diamondCut, f]

/-- The same with the well-founded rule at `Nat`'s `<` (`Nat.lt_wfRel`, its relation given as
`<` so that `grind` reads the decreases): the same VCs. -/
example (x₀ : Nat) (s₀ : St) :
    ⦃ fun _ s => s = s₀ ⦄ runBM diamond (0, x₀) ⦃ fun r _ _ => r = f x₀; totalEP ⦄ := by
  refine runBM_total_entry_wf (rel := (· < ·)) Nat.lt_wfRel.wf (fun j _ _ => diamondCut x₀ j)
    (fun j => 3 - j.1) (0, x₀) (fun _ _ _ => rfl) ?_
  rintro ⟨_ | _ | _ | _ | k, x⟩ <;> vcgen [diamond] <;> grind [diamondCut, f]

/-- The counting loop whose counter is in the state, from any state: the precondition gives the
cut map at the entry at index `22` (`runBM_total_entry_ghost_wf` at `Nat`'s `<`). -/
example : ⦃ fun _ _ => True ⦄ runBM Jumps.countCfg (0, ()) ⦃ fun r _ _ => r = 10; totalEP ⦄ :=
  runBM_total_entry_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf Jumps.countCut (0, ())
    (le_iSup_of_le 22 fun _ _ _ => rfl) Jumps.count_blocks

end FVM.Tests.Core.Logic.Contracts
