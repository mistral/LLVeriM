import FVM.Libraries.Concurrency.Pool.Events.Thread

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Events.Thread`

Events here are `(thread, payload)` pairs. Two interleavings of the same two threads have the same
projections; thread-relative dependencies are well formed in both and name the same events, while
indices of the log, the alternative, break under the re-interleaving. Then issue/resolve links.
-/

namespace FVM.Tests.Concurrency.Pool.Events.Thread

open FVM.Concurrency

/-- Events with their thread and their thread-relative dependencies. -/
abbrev Ev := Nat × List Nat

/-- Thread 0 and thread 1 each log an event, then one citing their own first event. -/
def L₁ : List Ev := [(0, []), (1, []), (0, [0]), (1, [0])]
/-- The same threads, thread 1 first. -/
def L₂ : List Ev := [(1, []), (1, [0]), (0, []), (0, [0])]

#guard projThr Prod.fst L₁ 0 == [(0, []), (0, [0])]
#guard projThr Prod.fst L₁ 1 == projThr Prod.fst L₂ 1
#guard L₁.filterMap (selThr 1) == [[], [0]]

/-- Selecting a thread's events is projecting on it and dropping the tag. -/
example : L₁.filterMap (selThr 0) = (projThr Prod.fst L₁ 0).map Prod.snd := filterMap_sel L₁ 0

/-- `L₂` re-interleaves `L₁`. -/
theorem same : SameThreads Prod.fst L₁ L₂ := by
  intro t
  by_cases h0 : t = 0
  · subst h0; decide
  · by_cases h1 : t = 1
    · subst h1; decide
    · simp [projThr, L₁, L₂, Ne.symm h0, Ne.symm h1]

example : DepsWf Prod.fst Prod.snd (.fin L₁) := by decide

/-- The re-interleaving keeps the dependencies well formed … -/
example : DepsWf Prod.fst Prod.snd (.fin L₂) :=
  DepsWf.of_sameThreads Prod.fst same (by decide)

-- … and every dependency names the same event: thread 1's dependency `0` is `(1, [])` in both.
example : lookup Prod.fst L₁ 1 0 = lookup Prod.fst L₂ 1 0 := lookup_of_sameThreads _ same 1 0
#guard lookup Prod.fst L₂ 1 0 == some (1, [])

-- The event at index 3 of the log is the second event of its thread.
#guard threadIndex Prod.fst L₁ 3 (by decide) == 1
example : lookup Prod.fst L₁ 1 1 = some (1, [0]) := lookup_threadIndex Prod.fst L₁ 3 (by decide)

/-- Dependencies as indices of the log, the alternative, are not kept: thread 1's second event
cites index 0, its own first event in `L₂`, but thread 0's first event in `L₁`; and in
`[(0, []), (1, []), (1, [1])]` the citation of index 1, thread 1's first event, names no earlier
event after re-interleaving to `[(1, []), (1, [1]), (0, [])]`, where index 1 is the citing event
itself. -/
example : DepsEarlier (fun e : Ev => e.2) [(0, []), (1, []), (1, [1])] ∧
    ¬ DepsEarlier (fun e : Ev => e.2) [(1, []), (1, [1]), (0, [])] := by decide

/-! ## Issue and resolve -/

/-- Events with their thread and their phase. -/
abbrev AEv := Nat × Phase

/-- Thread 0 issues an asynchronous operation, works, and resolves it; thread 1 interleaves. -/
example : AsyncWf Prod.fst Prod.snd
    (.fin ([(0, .issue), (1, .sync), (0, .sync), (1, .issue), (0, .resolve 0)] : List AEv)) := by
  decide

/-- A resolve must name an issue of its own thread … -/
example : ¬ AsyncWf Prod.fst Prod.snd (.fin ([(0, .issue), (1, .resolve 0)] : List AEv)) := by
  decide

/-- … and resolves it once. -/
example : ¬ AsyncWf Prod.fst Prod.snd
    (.fin ([(0, .issue), (0, .resolve 0), (0, .resolve 0)] : List AEv)) := by
  decide

-- The operations still in flight on one thread.
#guard pending id [Phase.issue, .sync, .issue, .resolve 0] == [2]

/-! ## Prefix-reachability by a relation -/

/-- A predicate that accepts only the logs of thread `0`'s events: prefix-closed. -/
def onlyZero (L : List Ev) : Prop := ∀ e ∈ L, e.1 = 0

theorem onlyZero_closed : PrefixClosed onlyZero := fun _ _ h e he => h e (List.mem_append_left _ he)

/-- **Prefix-reachability by the identity is prefix-closure**, and it gives prefix-reachability by
re-interleaving. -/
example : PrefixReachableBy (· = ·) onlyZero ∧ PrefixReachable Prod.fst onlyZero :=
  ⟨PrefixReachableBy.eq_iff.mpr onlyZero_closed, .of_prefixClosed _ onlyZero_closed⟩

/-- A predicate that is not prefix-closed is not prefix-reachable by the identity: a log ending in
thread `1`'s event is rejected, though a longer one is accepted. -/
example : ¬ PrefixReachableBy (· = ·) fun L : List Ev => L.getLast? ≠ some (1, []) := by
  intro h
  exact (PrefixReachableBy.eq_iff.mp h [(1, [])] [(0, [])] (by decide)) rfl

end FVM.Tests.Concurrency.Pool.Events.Thread
