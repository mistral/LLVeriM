import FVM.Core.Iteration.Laws

/-!
# Fuel: bounded unrolling of `iter` (docs: iteration layer, "FVM.Core.Iteration.Fuel")

`iterFuel step k` runs the loop `iter step` for at most `k` steps, the step that leaves included.
Where the fuel runs out, the unrolling continues with `stuck`, the bottom of the monad: divergence,
never an error. Over `Option` the result is `none`; over a base whose diverging runs keep their
events, it is the divergence that keeps the events emitted so far. So every unrolling is below the
loop (`iterFuel_le_iter`) and more fuel is more defined (`iterFuel_mono`).
Hence a run found with fuel is a run of the loop, and an unrolling that cannot be extended, such
as one whose every run leaves within the bound, is the loop (`iter_eq_iterFuel_of_maximal`).
Unlike `iter`, `iterFuel` reduces by `rfl` and `decide`, so kernel tests go through it.

`iterN step n` is the state after at most `n` steps, still running or returned, with no fixpoint
and no bottom: the loop is `n` steps, then the loop from where they stopped (`iter_eq_iterN`), a
prefix with "still running" read as `⊥` is below it (`iterN_le_iter`), and read as `stuck` it is
`iterFuel` (`iterN_stuck_eq_iterFuel`).

`Lean.Order.bot` is noncomputable, so the bottom used by `iterFuel` is `Stuck.stuck`, a computable
element proved to be the bottom (`stuck_eq_bot`).

Instances here: `Option` and the transformers `ExceptT`, `StateT`, `ReaderT`; a base defined in a
higher layer states its own.

**Credits.** The unrollings are the approximants of the loop's least fixpoint, after Kleene (1952)
(docs: credits, "The base and iteration layers"). Bounded unrolling and the unwinding check, which
shows that a loop never needs more than its bound, are CBMC's (Clarke, Kroening and Lerda, 2004)
(docs: credits, "The machine layer").
-/

open Lean.Order

namespace FVM

/-- A computable bottom: what an unrolling continues with where its fuel runs out. -/
class Stuck (m : Type → Type) [∀ α, CCPO (m α)] where
  /-- The computable bottom, at every type: `none` over `Option`. -/
  stuck {α : Type} : m α
  /-- `stuck` is below every computation, so it is the bottom (`stuck_eq_bot`), and running out of
  fuel is divergence, never an error. -/
  stuck_le {α : Type} (x : m α) : stuck ⊑ x

export Stuck (stuck stuck_le)

theorem stuck_eq_bot {m : Type → Type} [∀ α, CCPO (m α)] [Stuck m] {α : Type} :
    (stuck : m α) = Lean.Order.bot :=
  PartialOrder.rel_antisymm (stuck_le _) (bot_le _)

/-- `none`: the flat base's divergence. -/
instance : Stuck Option where
  stuck := none
  stuck_le _ := FlatOrder.rel.bot

instance {ε : Type} {m : Type → Type} [∀ α, CCPO (m α)] [Stuck m] : Stuck (ExceptT ε m) where
  stuck := ExceptT.mk stuck
  stuck_le x := stuck_le (m := m) x.run

instance {σ : Type} {m : Type → Type} [∀ α, CCPO (m α)] [Stuck m] : Stuck (StateT σ m) where
  stuck := fun _ => stuck
  stuck_le x := fun s => stuck_le (x s)

instance {ρ : Type} {m : Type → Type} [∀ α, CCPO (m α)] [Stuck m] : Stuck (ReaderT ρ m) where
  stuck := fun _ => stuck
  stuck_le x := fun r => stuck_le (x r)

section Fuel
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] [Stuck m] {S R : Type}

/-- The loop `iter step` run for at most `k` steps, the step that leaves included; where the fuel
runs out, it continues with `stuck`, the bottom (divergence, not an error). -/
def iterFuel (step : S → m (S ⊕ R)) : Nat → S → m R
  | 0, _ => stuck
  | k + 1, s => step s >>= kont (iterFuel step k)

omit [MonoBind m] in
@[simp] theorem iterFuel_zero (step : S → m (S ⊕ R)) (s : S) : iterFuel step 0 s = stuck := rfl

omit [MonoBind m] in
theorem iterFuel_succ (step : S → m (S ⊕ R)) (k : Nat) (s : S) :
    iterFuel step (k + 1) s = (step s >>= kont (iterFuel step k)) := rfl

/-- Every unrolling is below the loop: a run found with fuel is a run of the loop
(docs: iteration layer, "FVM.Core.Iteration.Fuel"). -/
theorem iterFuel_le_iter (step : S → m (S ⊕ R)) : ∀ k s, iterFuel step k s ⊑ iter step s
  | 0, _ => stuck_le _
  | k + 1, s => by
    rw [iterFuel_succ, iter_unfold]
    exact kont_bind_mono step (iterFuel_le_iter step k) s

theorem iterFuel_le_succ (step : S → m (S ⊕ R)) : ∀ k s, iterFuel step k s ⊑ iterFuel step (k + 1) s
  | 0, _ => stuck_le _
  | k + 1, s => kont_bind_mono step (iterFuel_le_succ step k) s

/-- More fuel is more defined. -/
theorem iterFuel_mono (step : S → m (S ⊕ R)) {k k' : Nat} (h : k ≤ k') (s : S) :
    iterFuel step k s ⊑ iterFuel step k' s := by
  induction h with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (iterFuel_le_succ step _ s)

/-- An unrolling that nothing extends is the loop
(docs: iteration layer, "FVM.Core.Iteration.Fuel"): every unrolling is below the loop, so an
unrolling whose value is below nothing but itself is the loop. Over `Option`, `some r` is such a
value. -/
theorem iter_eq_iterFuel_of_maximal (step : S → m (S ⊕ R)) (k : Nat) (s : S)
    (h : ∀ y, iterFuel step k s ⊑ y → y = iterFuel step k s) : iter step s = iterFuel step k s :=
  h _ (iterFuel_le_iter step k s)

end Fuel

/-! ## `n` steps of the loop -/

section IterN
variable {m : Type → Type} [Monad m] {S R : Type}

/-- The state of the loop `iter step` after at most `n` steps: `.inl s'` if it is still running at
`s'`, `.inr r` if it has returned `r`. Total and executable: no fixpoint. -/
def iterN (step : S → m (S ⊕ R)) : Nat → S → m (S ⊕ R)
  | 0, s => pure (.inl s)
  | n + 1, s => step s >>= Sum.elim (iterN step n) (fun r => pure (.inr r))

@[simp] theorem iterN_zero (step : S → m (S ⊕ R)) (s : S) : iterN step 0 s = pure (.inl s) := rfl

theorem iterN_succ (step : S → m (S ⊕ R)) (n : Nat) (s : S) :
    iterN step (n + 1) s = (step s >>= Sum.elim (iterN step n) (fun r => pure (.inr r))) := rfl

variable [LawfulMonad m]

theorem iterN_one (step : S → m (S ⊕ R)) (s : S) : iterN step 1 s = step s := by
  rw [iterN_succ]
  conv => rhs; rw [← bind_pure (step s)]
  congr 1; funext x; cases x <;> rfl

/-- `n + 1` steps are `n` steps, then one more if the loop is still running. -/
theorem iterN_succ' (step : S → m (S ⊕ R)) (n : Nat) (s : S) :
    iterN step (n + 1) s = (iterN step n s >>= Sum.elim step (fun r => pure (.inr r))) := by
  induction n generalizing s with
  | zero => rw [iterN_one, iterN_zero, pure_bind]; rfl
  | succ n ih =>
    rw [iterN_succ, iterN_succ, bind_assoc]
    congr 1; funext x
    cases x with
    | inl s' => exact ih s'
    | inr r => simp

/-- `k` steps then `n` more are `k + n` steps. -/
theorem iterN_add (step : S → m (S ⊕ R)) (k n : Nat) (s : S) :
    iterN step (k + n) s =
      (iterN step k s >>= Sum.elim (iterN step n) (fun r => pure (.inr r))) := by
  induction k generalizing s with
  | zero => rw [Nat.zero_add, iterN_zero, pure_bind]; rfl
  | succ k ih =>
    rw [Nat.add_right_comm, iterN_succ, iterN_succ, bind_assoc]
    congr 1; funext x
    cases x with
    | inl s' => exact ih s'
    | inr r => simp

variable [∀ α, CCPO (m α)] [MonoBind m]

/-- **The run is `n` steps, then the run from where they stopped**, for every `n`. Unfolding the
fixpoint `n` times; covers divergence and effects. -/
theorem iter_eq_iterN (step : S → m (S ⊕ R)) (n : Nat) (s : S) :
    iter step s = (iterN step n s >>= kont (iter step)) := by
  induction n generalizing s with
  | zero => rw [iterN_zero, pure_bind, kont_inl]
  | succ n ih =>
    rw [iterN_succ, bind_assoc, iter_unfold]
    congr 1; funext x
    cases x with
    | inl s' => exact ih s'
    | inr r => simp

/-- **A finite prefix of steps is below the run**: `n` steps, with "still running" read as `⊥`. -/
theorem iterN_le_iter (step : S → m (S ⊕ R)) (n : Nat) (s : S) :
    (iterN step n s >>= kont (fun _ => ⊥)) ⊑ iter step s := by
  rw [iter_eq_iterN step n s]
  refine MonoBind.bind_mono_right fun x => ?_
  cases x with
  | inl s' => exact bot_le _
  | inr r => exact PartialOrder.rel_refl

/-- A prefix that returned in every branch, with effects `y`, is the whole run. -/
theorem iter_of_iterN_inr (step : S → m (S ⊕ R)) (n : Nat) (s : S) (y : m R)
    (h : iterN step n s = Sum.inr <$> y) : iter step s = y := by
  rw [iter_eq_iterN step n s, h, bind_map_left]
  simp

/-- A prefix of `n` steps that is still running at `s'` and has no effect: the run from `s` is the
run from `s'`. -/
theorem iter_of_iterN_inl (step : S → m (S ⊕ R)) (n : Nat) (s s' : S)
    (h : iterN step n s = pure (.inl s')) : iter step s = iter step s' := by
  rw [iter_eq_iterN step n s, h, pure_bind, kont_inl]

omit [MonoBind m] in
/-- **`n` steps with "still running" read as out of fuel are `iterFuel`**:
a prefix of `n` steps and the unrolling with fuel `n` are one notion
(docs: iteration layer, "FVM.Core.Iteration.Fuel"). -/
theorem iterN_stuck_eq_iterFuel [Stuck m] (step : S → m (S ⊕ R)) (n : Nat) (s : S) :
    (iterN step n s >>= kont (fun _ => stuck)) = iterFuel step n s := by
  induction n generalizing s with
  | zero => rw [iterN_zero, pure_bind, kont_inl, iterFuel_zero]
  | succ n ih =>
    rw [iterN_succ, iterFuel_succ, bind_assoc]
    congr 1; funext x
    cases x with
    | inl s' => exact ih s'
    | inr r => simp

end IterN

/-! ## Over `Option`: `iter` is the supremum of its unrollings -/

section OptionFuel
variable {S R : Type}

/-- In the flat order, `some r` is maximal. -/
theorem _root_.Option.eq_of_some_le {α : Type} {a : α} {y : Option α} (h : some a ⊑ y) : y = some a := by
  generalize hx : some a = x at h
  cases h with
  | bot => cases hx
  | refl => rfl

/-- A result found with fuel is the loop's result. -/
theorem iter_eq_some_of_iterFuel {step : S → Option (S ⊕ R)} {k : Nat} {s : S} {r : R}
    (h : iterFuel step k s = some r) : iter step s = some r := by
  have hle := iterFuel_le_iter step k s
  rw [h] at hle
  exact _root_.Option.eq_of_some_le hle

/-- Adequacy of fuel: the loop returns `r` iff some unrolling does
(docs: iteration layer, "FVM.Core.Iteration.Fuel"). The forward direction is fixpoint induction; its
motive is admissible because `some r` is maximal in the flat order. -/
theorem iter_eq_some_iff (step : S → Option (S ⊕ R)) (s : S) (r : R) :
    iter step s = some r ↔ ∃ k, iterFuel step k s = some r := by
  refine ⟨?_, fun ⟨k, hk⟩ => iter_eq_some_of_iterFuel hk⟩
  revert s r
  apply iter.fixpoint_induct step (fun X => ∀ s r, X s = some r → ∃ k, iterFuel step k s = some r)
  · exact admissible_pi _ fun s => admissible_pi _ fun r =>
      adm_at s (Option.admissible_eq_some _ r)
  · intro X ih s r h
    change (step s >>= kont X) = some r at h
    cases hs : step s with
    | none => rw [hs] at h; cases h
    | some x =>
      rw [hs] at h
      cases x with
      | inl s' =>
        obtain ⟨k, hk⟩ := ih s' r h
        exact ⟨k + 1, by rw [iterFuel_succ, hs]; exact hk⟩
      | inr r' => exact ⟨1, by rw [iterFuel_succ, hs]; exact h⟩

end OptionFuel

end FVM
