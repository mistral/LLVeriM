import FVM.Core.Effects.Fixes

/-!
# Tests for `FVM.Core.Effects.Fixes`

Over a pair of counters, a computation that counts in the first keeps the second (`Fixes Prod.snd`),
by one walk of its body (`semwalk`): a loop whose `modify` leaves the side goal that the setter
keeps the second counter (closed by `rfl`, the discharger), a guarded `throw`, a handler, a lifted
result and a `get`. What keeps the second counter keeps every function of it (`Fixes.comp`); a
`modify` of the second counter does not keep it.

The invariant "the first counter is at most the second" (`SemM.Preserves`) is kept by a `get` that
guards a `set`, by the three primitives of a toy frame semantics that calls and raises the
counters, hence by each of its machine steps, along every run of its event step and where one
halts; a `set` outside the invariant does not keep it.
-/

namespace FVM.Tests.Core.Effects.Fixes

open FVM

/-- Computations with a boolean outcome, two counters as the state and no event. -/
abbrev FM := SemM Bool (Nat × Nat) Unit

/-- Adds the elements of `l` to the first counter, failing at a `0`, then reads it. -/
def count (l : List Nat) : FM Nat := do
  for n in l do
    modify fun s => (s.1 + n, s.2)
    if n = 0 then throw false
  let _ ← tryCatch (liftExcept (.error true : Except Bool Nat)) fun _ => pure 0
  let s ← get
  pure s.1

/-- **`count` keeps the second counter**, by one walk: the side goal of each `modify`, that its
setter keeps the second counter, is closed by `rfl`. -/
theorem fixes_count (l : List Nat) : Fixes Prod.snd (count l) := by
  unfold count; semwalk (disch := rfl)

/-- What keeps the second counter keeps every function of it. -/
example (l : List Nat) : Fixes (fun s : Nat × Nat => s.2 * 2) (count l) :=
  (fixes_count l).comp (· * 2)

/-- **A `modify` of the second counter does not keep it**: from `(0, 0)` it ends at `(0, 1)`. -/
example : ¬ Fixes Prod.snd (modify fun s : Nat × Nat => (s.1, s.2 + 1) : FM PUnit) := fun h => by
  have := h.run (o := Orc.zero) (s := (0, 0)) (l := []) (r := .ok ⟨⟩) (s' := (0, 1)) rfl
  exact absurd this (by decide)

/-! ## Keeping an invariant -/

/-- The invariant: the first counter is at most the second. -/
def Le (s : Nat × Nat) : Prop := s.1 ≤ s.2

/-- Raises the first counter by one while it stays at most the second, and fails otherwise. -/
def raise : FM Unit := do
  let s ← get
  if s.1 < s.2 then set (s.1 + 1, s.2) else throw false

/-- **`raise` keeps `Le`**: its `get` names the state, whose first counter is below the second in
the branch that sets. -/
theorem preserves_raise : SemM.Preserves Le raise := by
  unfold raise
  refine SemM.Preserves.get_bind fun s _ => ?_
  split
  · exact SemM.Preserves.set' (by unfold Le; omega)
  · exact SemM.Preserves.throw' _

/-- A frame semantics over `FM`: the call `k` raises the second counter by `k`; the frame `k`
returns at `0`, calls `k / 2` at an even `k`, and raises the first counter at an odd one. -/
def toy : FrameSem FM Nat Nat Unit where
  init k := do modify fun s => (s.1, s.2 + k); pure k
  fstep k :=
    if k = 0 then pure (.inr (.inl ()))
    else if k % 2 = 0 then pure (.inr (.inr (k / 2, k - 1)))
    else do raise; pure (.inl (k - 1))
  resume k _ := pure (.inl k)

/-- **Every machine step of `toy` keeps `Le`**, from its three primitives. -/
theorem preserves_mstep (ms : MState Nat Nat Unit) : SemM.Preserves Le (mstep toy ms) := by
  refine SemM.Preserves.mstep (fun k => ?_) (fun k => ?_) (fun _ _ => SemM.Preserves.pure' _) ms
  · exact (SemM.Preserves.modify' fun (s : Nat × Nat) (h : Le s) =>
      show Le (s.1, s.2 + k) by unfold Le at h ⊢; omega).bind fun _ => SemM.Preserves.pure' _
  · show SemM.Preserves Le (if k = 0 then _ else _)
    split
    · exact SemM.Preserves.pure' _
    · split
      · exact SemM.Preserves.pure' _
      · exact preserves_raise.bind fun _ => SemM.Preserves.pure' _

/-- **Every configuration that the machine reaches keeps `Le`**, at every oracle. -/
example (o : Orc) (x y : MState Nat Nat Unit × (Nat × Nat)) (t : List Unit)
    (h : TStep.Star (SemM.machineStep toy o) x t y) (hx : Le x.2) : Le y.2 :=
  SemM.Preserves.star preserves_mstep h hx

/-- **A run of the machine that halts keeps `Le`**, with a result or an outcome. -/
example (o : Orc) (x : MState Nat Nat Unit × (Nat × Nat)) (t : List Unit)
    (r : Except Bool Unit × (Nat × Nat)) (h : TStep.Halts (SemM.machineStep toy o) x t r)
    (hx : Le x.2) : Le r.2 :=
  SemM.Preserves.halts preserves_mstep h hx

/-- What keeps the second counter keeps every property of it, and keeps it from a known start. -/
example (l : List Nat) : SemM.Preserves (fun s : Nat × Nat => s.2 % 2 = 0) (count l) :=
  SemM.Preserves.of_fixes (fixes_count l) (· % 2 = 0)

example (l : List Nat) (v : Nat) : SemM.Preserves (fun s : Nat × Nat => s.2 = v) (count l) :=
  (FixesFrom.of_fixes (fixes_count l)).preserves

/-- **Setting a state outside the invariant does not keep it**: from `(0, 0)` it ends at
`(1, 0)`. -/
example : ¬ SemM.Preserves Le (set ((1, 0) : Nat × Nat) : FM PUnit) := fun h => by
  have := h Orc.zero (0, 0) [] (.ok ⟨⟩) (1, 0) (by unfold Le; decide) rfl
  exact absurd this (by unfold Le; decide)

end FVM.Tests.Core.Effects.Fixes
