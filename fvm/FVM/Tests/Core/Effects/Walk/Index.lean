import FVM.Core.Effects.Walk.Index
import FVM.Core.Effects.Walk

/-!
# Tests for `FVM.Core.Effects.Walk.Index`

A toy property with a computed index, a bound on what a run emits: `Emits n x`, every halted run of
`x` emits at most `n` events. The index of a bind is the sum of its parts' (`Emits.bind`), of a
branch the maximum (`Emits.ite`), what is left of `n` after `a` is `n - a` (`Emits.bind_res`), and
`Emits.mono` is the last resort. One lemma per definition, each proved by `semwalk_idx`: the first
part of each bind is synthesised (its index found by unification), the rest checked at the
residual, a `match` in the rest split, and a leaf whose index differs from the goal's compared by
the discharger. A known index of `Emits.bind`'s form (`n + 2`) is split syntactically instead.
-/

namespace FVM.Tests.Core.Effects.Walk.Index

open FVM

/-- The computations of the tests: a boolean outcome, a counter as the state, numbers as events. -/
abbrev XM := SemM Bool Nat Nat

/-- **At most `n` events**: every halting run of `x` emits at most `n` events. -/
def Emits {α : Type} (n : Nat) (x : XM α) : Prop :=
  ∀ o s l y, x.run o s = .ret l y → l.length ≤ n

namespace Emits

variable {α β : Type}

theorem mono {a n : Nat} {x : XM α} (h : Emits a x) (hle : a ≤ n) : Emits n x :=
  fun o s l y hx => Nat.le_trans (h o s l y hx) hle

theorem pure (v : α) : Emits 0 (Pure.pure v : XM α) := by
  intro o s l y h; rw [SemM.run_pure] at h; cases h; exact Nat.le_refl _

/-- **The exact rule at a bind**: the parts' indices added. -/
theorem bind {a b : Nat} {x : XM β} {f : β → XM α} (hx : Emits a x) (hf : ∀ v, Emits b (f v)) :
    Emits (a + b) (x >>= f) := by
  intro o s l y h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div t => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r, s₁⟩ := p
    rw [hxr, T.ret_bind] at h
    have h₁ := hx o s l₁ (r, s₁) hxr
    obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
    have h₂' : l₂.length ≤ b := by
      cases r with
      | error e => cases h₂; exact Nat.zero_le _
      | ok v => exact hf v o s₁ l₂ y h₂
    rw [List.length_append]; exact Nat.add_le_add h₁ h₂'

/-- **The residual rule at a bind**: the rest within what is left of `n` after the first part. -/
theorem bind_res {a n : Nat} {x : XM β} {f : β → XM α} (hx : Emits a x)
    (hf : ∀ v, Emits (n - a) (f v)) (h : a ≤ n) : Emits n (x >>= f) :=
  (hx.bind hf).mono (by omega)

/-- **The exact rule at a branch**: the maximum of the branches' indices. -/
theorem ite {a b : Nat} {c : Prop} [Decidable c] {x y : XM α} (hx : Emits a x) (hy : Emits b y) :
    Emits (max a b) (if c then x else y) := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact hx.mono (Nat.le_max_left _ _)
  · simp only [hc, ite_false]; exact hy.mono (Nat.le_max_right _ _)

theorem emit (e : Nat) : Emits 1 (SemM.emit e : XM Unit) := by
  intro o s l y h; rw [SemM.run_emit] at h; cases h; exact Nat.le_refl _

theorem get : Emits 0 (MonadState.get : XM Nat) := by
  intro o s l y h; cases h; exact Nat.zero_le _

theorem modify (f : Nat → Nat) : Emits 0 (modify f : XM PUnit) := by
  intro o s l y h; cases h; exact Nat.zero_le _

attribute [semwalk] pure bind bind_res ite emit get modify
attribute [semwalk low] mono

end Emits

/-! ## One lemma per definition -/

/-- Bump the counter and emit `e`. -/
def tick (e : Nat) : XM Unit := do
  modify (· + 1)
  SemM.emit e

@[semwalk] theorem emits_tick (e : Nat) : Emits 1 (tick e) := by
  unfold tick; semwalk_idx (disch := decide)

/-- Two ticks. -/
def pair : XM Unit := do
  tick 1
  tick 2

@[semwalk] theorem emits_pair : Emits 2 pair := by
  unfold pair; semwalk_idx (disch := decide)

/-- A branch in a `do` block: the block continues at a join point, so the branch is split and each
branch checked at the residual. -/
def choose3 (b : Bool) : XM Unit := do
  if b then pair else tick 3
  tick 4

@[semwalk] theorem emits_choose3 (b : Bool) : Emits 3 (choose3 b) := by
  unfold choose3; semwalk_idx (disch := decide)

/-- A branch as the first part of a bind: synthesised, its index the join of the branches'
(`Emits.ite`). -/
def choose3' (b : Bool) : XM Unit :=
  (if b then pair else tick 3) >>= fun _ => tick 4

theorem emits_choose3' (b : Bool) : Emits 3 (choose3' b) := by
  unfold choose3'; semwalk_idx (disch := decide)

/-- A `match` in the rest: split, each branch checked at the residual. -/
def stepK (k : Nat) : XM Nat := do
  let n ← get
  match k with
  | 0 => pure n
  | k + 1 => do
    pair
    pure (n + k)

@[semwalk] theorem emits_stepK (k : Nat) : Emits 2 (stepK k) := by
  unfold stepK; semwalk_idx (disch := decide)

/-- The definitions so far, in sequence: `3 + 2 + 1` events. -/
def prog : XM Nat := do
  choose3 true
  let r ← stepK 2
  tick r
  pure r

theorem emits_prog : Emits 6 prog := by
  unfold prog; semwalk_idx (disch := decide)

/-- A goal whose index is too small is not closed. -/
example : True := by
  fail_if_success (have : Emits 5 prog := by unfold prog; semwalk_idx (disch := decide); done)
  trivial

/-- A `match` as the first part of a bind is not synthesised, and the walk leaves it open; its
index is given (`bind_res` with `a := 2`). -/
def pick (k : Nat) : XM Unit :=
  (match k with
    | 0 => tick 0
    | _ => pair) >>= fun _ => tick 5

/-- In a `do` block the same `match` is split: the block continues at a join point. -/
def pickDo (k : Nat) : XM Unit := do
  match k with
  | 0 => tick 0
  | _ => pair
  tick 5

example (k : Nat) : Emits 3 (pickDo k) := by
  unfold pickDo; semwalk_idx (disch := decide)

example (k : Nat) : Emits 3 (pick k) := by
  unfold pick
  fail_if_success (semwalk_idx (disch := decide); done)
  exact Emits.bind_res (a := 2) (by split <;> semwalk_idx (disch := decide))
    (fun _ => emits_tick 5) (by decide)

/-- A known index of the exact rule's form is split syntactically: at `n + 2`, `Emits.bind` checks
the first tick at `n`, which the walk does not close (`1 ≤ n` is not known), and the second at `2`.
The residual rule, applied by hand, checks the second tick at what is left. -/
example (n : Nat) : Emits (n + 2) pair := by
  unfold pair
  fail_if_success (semwalk_idx (disch := omega); done)
  exact Emits.bind_res (emits_tick 1) (fun _ => by semwalk_idx (disch := omega)) (by omega)

end FVM.Tests.Core.Effects.Walk.Index
