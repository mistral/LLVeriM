import FVM.Libraries.Concurrency.Pool.Commute

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Commute`: a system of counters

`ctr`: every thread has a counter; a move of thread `i` emits its counter's value as `i`'s own
event and increments it. A move touches its own thread only, so it is local (`MoveSys`), and every
common-thread re-ordering of a run with one event per move is a run (`MoveSys.reorder`): the run in
which the main thread moves, then thread `[0]`, has a re-ordering in which thread `[0]` moves first.
`ctr2`: moves of two events; a common-thread re-ordering that splits them is no run's log, the
re-ordering of whole moves is a run (`MoveSys.reorderB`).
-/

namespace FVM.Tests.Concurrency.Pool.Commute

open FVM.Concurrency

/-- The counters after thread `i`'s move. -/
def bump (s : Tid → Nat) (i : Tid) : Tid → Nat := fun x => if x = i then s i + 1 else s x

/-- The system of counters. -/
def ctr : MoveSys (Tid → Nat) Nat Empty where
  step s i l s' := l = [(i, .ev (s i))] ∧ s' = bump s i
  agree s s' x := s x = s' x
  inv _ := True
  agree_refl _ _ := rfl
  agree_symm h := h.symm
  agree_trans h₁ h₂ := h₁.trans h₂
  inv_step _ _ := trivial
  inv_agree _ _ := trivial
  tags := by
    rintro s s' i l ⟨rfl, -⟩ e he
    rw [List.mem_singleton] at he; rw [he]
  frame := by
    rintro s s' i l ⟨rfl, rfl⟩ x hx
    have : x ≠ i := fun h => hx (.inl h)
    simp [bump, this]
  loc := by
    rintro s s₁ s' i l - ⟨rfl, rfl⟩ hag
    have hi : s i = s' i := hag i (.inl rfl)
    refine ⟨bump s' i, ⟨by rw [hi], rfl⟩, fun x hx => ?_⟩
    simp only [bump]
    split
    · rw [hi]
    · exact hag x hx

/-- The main thread moves, then thread `[0]`. -/
theorem run₀ : ctr.Runs (fun _ => 0) [(.root, [(.root, .ev 0)]), ([0], [([0], .ev 0)])]
    (bump (bump (fun _ => 0) .root) [0]) :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

/-- **Thread `[0]` can move first**: the re-ordering keeps the common-thread order (the two events
are about different threads), so it is a run's log. -/
example : ∃ ms t, ctr.Runs (fun _ => 0) ms t ∧
    logOf ms = [(([0] : Tid), (.ev 0 : PoolEv Nat Empty)), (Tid.root, .ev 0)] := by
  obtain ⟨ms, t, h, hl, -⟩ := MoveSys.reorder [([0], .ev 0), (.root, .ev 0)] trivial run₀
    (by decide) (SameCommon.of_threads (by decide))
  exact ⟨ms, t, h, hl⟩


/-! ## Moves that emit two events

`ctr2`: a move of thread `i` emits its counter's value and the next as two events of `i`, and adds
two. A common-thread re-ordering may put the other thread's event between them (`Lint`): it keeps
the common-thread order, but no run emits it, since a move's events come together. Re-ordering whole
moves
(`MoveSys.reorderB`) has no such bound: the run with the two moves swapped is a run. -/

/-- The counters after thread `i`'s move of two events. -/
def bump2 (s : Tid → Nat) (i : Tid) : Tid → Nat := fun x => if x = i then s i + 2 else s x

/-- The system of counters whose moves emit two events. -/
def ctr2 : MoveSys (Tid → Nat) Nat Empty where
  step s i l s' := l = [(i, .ev (s i)), (i, .ev (s i + 1))] ∧ s' = bump2 s i
  agree s s' x := s x = s' x
  inv _ := True
  agree_refl _ _ := rfl
  agree_symm h := h.symm
  agree_trans h₁ h₂ := h₁.trans h₂
  inv_step _ _ := trivial
  inv_agree _ _ := trivial
  tags := by
    rintro s s' i l ⟨rfl, -⟩ e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  frame := by
    rintro s s' i l ⟨rfl, rfl⟩ x hx
    have : x ≠ i := fun h => hx (.inl h)
    simp [bump2, this]
  loc := by
    rintro s s₁ s' i l - ⟨rfl, rfl⟩ hag
    have hi : s i = s' i := hag i (.inl rfl)
    refine ⟨bump2 s' i, ⟨by rw [hi], rfl⟩, fun x hx => ?_⟩
    simp only [bump2]
    split
    · rw [hi]
    · exact hag x hx

/-- The main thread's move. -/
def mvM : Tid × List (Ev Nat Empty) := (.root, [(.root, .ev 0), (.root, .ev 1)])

/-- Thread `[0]`'s move. -/
def mv0 : Tid × List (Ev Nat Empty) := ([0], [([0], .ev 0), ([0], .ev 1)])

/-- The main thread moves, then thread `[0]`. -/
theorem run₂ : ctr2.Runs (fun _ => 0) [mvM, mv0] (bump2 (bump2 (fun _ => 0) .root) [0]) :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

/-- The two moves touch no common thread. -/
theorem apart_mv : Apart blockAbout mvM mv0 := by
  intro t h
  simp only [mvM, blockAbout, about, PoolEv.names, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_self, beq_iff_eq] at h
  subst h
  decide

/-- **Whole moves re-ordered**: thread `[0]`'s move first is a run. -/
example : ∃ t, ctr2.Runs (fun _ => 0) [mv0, mvM] t :=
  let ⟨t, h, _⟩ := MoveSys.reorderB [mv0, mvM] trivial run₂ (SameProj.swap_apart [] [] apart_mv)
  ⟨t, h⟩

/-- The interleaving that splits both moves. -/
def Lint : List (Ev Nat Empty) := [(.root, .ev 0), ([0], .ev 0), (.root, .ev 1), ([0], .ev 1)]

/-- It keeps the common-thread order of the run's log. -/
example : SameCommon (logOf [mvM, mv0]) Lint := SameCommon.of_threads (by decide)

/-- **But no run emits it**: a move's two events come together. -/
example : ¬ ∃ ms t, ctr2.Runs (fun _ => 0) ms t ∧ logOf ms = Lint := by
  rintro ⟨ms, t, h, hl⟩
  cases h with
  | nil => simp [Lint] at hl
  | cons hs _ =>
    obtain ⟨rfl, -⟩ := hs
    simp [Lint] at hl

end FVM.Tests.Concurrency.Pool.Commute
