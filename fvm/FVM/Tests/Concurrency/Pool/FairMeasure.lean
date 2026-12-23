import FVM.Tests.Concurrency.Pool.Terminates
import FVM.Libraries.Concurrency.Pool.FairMeasure

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.FairMeasure`

On the spin wait of the `Terminates` tests (`spin`: the main thread sets a flag, thread `[0]` spins
on it), which does not terminate at the scheduler that always picks thread `[0]`:

- the fair measure rule proves that it terminates at every schedule weakly fair to every thread,
  which the `Terminates` tests prove by hand for this program (`spin_fair`). The invariant: the
  start, or a configuration from which every interleaving ends within some number of moves
  (`allEnd?`); the measure: the least such number, `11` at the start, from which no number works.
  At the start the helper is the main thread, whose store leads where every interleaving ends
  within `10` moves, while thread `[0]`'s spin keeps the start as it is; past it, every thread
  that can move is a helper, each move lowering the least number;
- a run that does not terminate is an infinite run: at the scheduler that always picks thread
  `[0]`, the run from the start does not terminate, so it is an infinite run, through the
  invariant.
-/

namespace FVM.Tests.Concurrency.Pool.FairMeasure

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy
  FVM.Tests.Concurrency.Pool.Terminates FVM.Tests.Core.Memory.Toy

/-- A least number with a property that some number has. -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hc : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hpj⟩ := hc
      exact ih j hj hpj
    · exact ⟨n, hn, fun j hj hpj => hc ⟨j, hj, hpj⟩⟩

/-- Every interleaving from `k` at `po` ends within some number of moves. -/
def Ends (po : POrc) (k : Cfg TM TM Nat Ctl Nat) : Prop :=
  ∃ n, allEnd? prog po (bad prog) n k = true

open Classical in
/-- The least number of moves within which every interleaving from `k` ends, `11` if none. -/
noncomputable def fuel (po : POrc) (k : Cfg TM TM Nat Ctl Nat) : Nat :=
  if h : Ends po k then Classical.choose (exists_least h) else 11

theorem fuel_spec {po : POrc} {k : Cfg TM TM Nat Ctl Nat} (h : Ends po k) :
    allEnd? prog po (bad prog) (fuel po k) k = true ∧
      ∀ j, j < fuel po k → ¬ allEnd? prog po (bad prog) j k = true := by
  simp only [fuel, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_least h)

theorem fuel_le {po : POrc} {k : Cfg TM TM Nat Ctl Nat} {n : Nat}
    (h : allEnd? prog po (bad prog) n k = true) : fuel po k ≤ n :=
  Nat.le_of_not_lt fun hlt => (fuel_spec ⟨n, h⟩).2 n hlt h

/-- The check after one move: a check within `n + 1` moves passes within `n` from where an ok move
leads. -/
theorem allEnd?_move {po : POrc} {n : Nat} {k k' : Cfg TM TM Nat Ctl Nat} {i : Tid}
    {l : List (Ev Nat Unit)} (h : allEnd? prog po (bad prog) (n + 1) k = true)
    (hi : i ∈ k.readyList) (hm : move prog po k i = some (.ret l (.ok (), k'))) :
    allEnd? prog po (bad prog) n k' = true := by
  simp only [allEnd?, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 i hi
  rw [hm] at this
  exact this

/-- The check at a move that faults or diverges: the fault is not bad, and no move diverges. -/
theorem allEnd?_fault {po : POrc} {n : Nat} {k : Cfg TM TM Nat Ctl Nat} {i : Tid}
    (h : allEnd? prog po (bad prog) n k = true) (hi : i ∈ k.readyList) :
    (∀ l f k', move prog po k i = some (.ret l (.error f, k')) →
      ¬ bad prog (.error (i, f), k')) ∧ ∀ s, move prog po k i ≠ some (.div s) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [allEnd?, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 i hi
    refine ⟨fun l f k' hm => ?_, fun s hm => ?_⟩
    · rw [hm] at this; simpa using this
    · rw [hm] at this; cases this

/-- The check at a stop: the stop is not bad. -/
theorem allEnd?_stop {po : POrc} {n : Nat} {k : Cfg TM TM Nat Ctl Nat}
    (h : allEnd? prog po (bad prog) n k = true) (hr : k.readyList = []) :
    ¬ bad prog (.ok (), k) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [allEnd?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hr] at h
    simpa using h.1

/-- **An ok move from where every interleaving ends lowers the least number of moves.** -/
theorem fuel_move {po : POrc} {k k' : Cfg TM TM Nat Ctl Nat} {i : Tid} {l : List (Ev Nat Unit)}
    (h : Ends po k) (hi : i ∈ k.readyList) (hm : move prog po k i = some (.ret l (.ok (), k'))) :
    Ends po k' ∧ fuel po k' < fuel po k := by
  obtain ⟨hf, -⟩ := fuel_spec h
  cases e : fuel po k with
  | zero => rw [e] at hf; cases hf
  | succ n =>
    rw [e] at hf
    have h' := allEnd?_move hf hi hm
    exact ⟨⟨n, h'⟩, Nat.lt_succ_of_le (fuel_le h')⟩

/-- The threads that can move at the start: the main thread and thread `[0]`. -/
theorem spin_ready : spin.readyList = [Tid.root, Tid.root.child 0] := rfl

/-- Thread `[0]`'s move at the start finds the flag unset and keeps the start as it is. -/
theorem spin_move_child (po : POrc) :
    move prog po spin (Tid.root.child 0) = some (.ret [] (.ok (), spin)) := rfl

/-- The main thread's move at the start: it does not fault or diverge, and from where it leads
every interleaving ends within `10` moves. -/
theorem spin_move_root (po : POrc) : (match move prog po spin .root with
    | some (.ret _ (.ok (), k')) => allEnd? prog po (bad prog) 10 k'
    | some (.ret _ (.error f, k')) => !decide (bad prog (.error (.root, f), k'))
    | _ => false) = true := rfl

/-- **From the start, no number of moves bounds every interleaving**: thread `[0]` can spin. -/
theorem spin_not_ends (po : POrc) : ¬ Ends po spin := by
  rintro ⟨n, h⟩
  induction n with
  | zero => cases h
  | succ n ih =>
    exact ih (allEnd?_move h (by rw [spin_ready]; simp) (spin_move_child po))

theorem fuel_spin (po : POrc) : fuel po spin = 11 := by
  simp only [fuel, spin_not_ends po, ↓reduceDIte]

/-- The invariant: the start, or a configuration from which every interleaving ends. -/
def Inv (po : POrc) (k : Cfg TM TM Nat Ctl Nat) : Prop := k = spin ∨ Ends po k

/-- The helpers: the main thread at the start, any thread that can move past it. -/
def Helper (po : POrc) (k : Cfg TM TM Nat Ctl Nat) (h : Tid) : Prop :=
  (k = spin ∧ h = .root) ∨ (Ends po k ∧ h ∈ k.readyList)

/-- The moves at the start: the main thread's leads where every interleaving ends, within `10`
moves; thread `[0]`'s keeps the start. -/
theorem spin_moves {po : POrc} {i : Tid} {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat Ctl Nat}
    (hi : i ∈ spin.readyList) (hm : move prog po spin i = some (.ret l (.ok (), k'))) :
    (i = .root ∧ Ends po k' ∧ fuel po k' ≤ 10) ∨ (i = Tid.root.child 0 ∧ k' = spin) := by
  rw [spin_ready] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · have hc := spin_move_root po
    rw [hm] at hc
    exact .inl ⟨rfl, ⟨10, hc⟩, fuel_le hc⟩
  · rw [spin_move_child po] at hm
    cases hm
    exact .inr ⟨rfl, rfl⟩

/-- **The fair measure rule proves the spin wait's fair termination**: it terminates at every
schedule weakly fair to every thread (`spin_fair`, proved by hand in the `Terminates` tests). -/
theorem spin_fair_rule : PoolTerminatesFair Criterion.all prog (bad prog) spin := by
  intro po hf
  refine fairEnd_of_helper (Inv po) (fuel po) (Helper po) (fun _ _ => 0)
    (fun k hk hr => ?_) (fun k i l k' hk hi hm => ?_) (fun k i l f k' hk hi hm => ?_)
    (fun k i s hk hi => ?_) (fun k hk hr => ?_) (fun k h _ hh => ?_)
    (fun k h l k' hk hh hi hm => ?_) (fun k h i l k' hk hh hih hi hm hν => ?_) spin (.inl rfl) hf
  · -- a stop is not bad
    rcases hk with rfl | ⟨n, hn⟩
    · rw [spin_ready] at hr; cases hr
    · exact allEnd?_stop hn hr
  · -- an ok move keeps the invariant and does not raise the measure
    rcases hk with rfl | hk
    · rcases spin_moves hi hm with ⟨-, he, hle⟩ | ⟨-, rfl⟩
      · exact ⟨.inr he, by rw [fuel_spin]; omega⟩
      · exact ⟨.inl rfl, Nat.le_refl _⟩
    · obtain ⟨he, hlt⟩ := fuel_move hk hi hm
      exact ⟨.inr he, Nat.le_of_lt hlt⟩
  · -- a fault is not bad
    rcases hk with rfl | ⟨n, hn⟩
    · rw [spin_ready] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hc := spin_move_root po
        rw [hm] at hc
        simpa using hc
      · rw [spin_move_child po] at hm; cases hm
    · exact (allEnd?_fault hn hi).1 l f k' hm
  · -- no move diverges
    rcases hk with rfl | ⟨n, hn⟩
    · intro hm
      rw [spin_ready] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hc := spin_move_root po
        rw [hm] at hc
        cases hc
      · rw [spin_move_child po] at hm; cases hm
    · exact (allEnd?_fault hn hi).2 s
  · -- a helper where a thread can move
    rcases hk with rfl | hk
    · exact ⟨.root, .inl ⟨rfl, rfl⟩⟩
    · cases e : k.readyList with
      | nil => exact absurd e hr
      | cons i is => exact ⟨i, .inr ⟨hk, by rw [e]; exact List.mem_cons_self ..⟩⟩
  · -- a helper can move
    rcases hh with ⟨rfl, rfl⟩ | ⟨-, hi⟩
    · rfl
    · exact (List.mem_filter.mp hi).2
  · -- a helper's move lowers the measure
    rcases hh with ⟨rfl, rfl⟩ | ⟨he, -⟩
    · rcases spin_moves hi hm with ⟨-, -, hle⟩ | ⟨e, -⟩
      · exact .inl (by rw [fuel_spin]; omega)
      · cases e
    · exact .inl (fuel_move he hi hm).2
  · -- another thread's move that keeps the measure keeps the helper
    rcases hh with ⟨rfl, rfl⟩ | ⟨he, -⟩
    · rcases spin_moves hi hm with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact absurd rfl hih
      · exact ⟨.inl ⟨rfl, rfl⟩, Nat.le_refl _⟩
    · exact absurd hν (Nat.ne_of_lt (fuel_move he hi hm).2)

/-- **A run that does not terminate is an infinite run**: at the scheduler that always picks
thread `[0]`, the run from the start does not terminate, and it is an infinite run through the
invariant. -/
example : ∃ r ls, r 0 = spin ∧ IsRun prog po1 r ls ∧ ∀ n, Inv po1 (r n) := by
  refine exists_isRun_of_not_terminatesAt (bad := bad prog) (Inv po1)
    (fun k hk hr => ?_) (fun k i l k' hk hi hm => ?_) (fun k i l f k' hk hi hm => ?_)
    (fun k i s hk hi => ?_) (.inl rfl) (not_poolTerminatesAt_of_isRun spin_isRun)
  · rcases hk with rfl | ⟨n, hn⟩
    · rw [spin_ready] at hr; cases hr
    · exact allEnd?_stop hn hr
  · rcases hk with rfl | hk
    · rcases spin_moves hi hm with ⟨-, he, -⟩ | ⟨-, rfl⟩
      · exact .inr he
      · exact .inl rfl
    · exact .inr (fuel_move hk hi hm).1
  · rcases hk with rfl | ⟨n, hn⟩
    · rw [spin_ready] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hc := spin_move_root po1
        rw [hm] at hc
        simpa using hc
      · rw [spin_move_child po1] at hm; cases hm
    · exact (allEnd?_fault hn hi).1 l f k' hm
  · rcases hk with rfl | ⟨n, hn⟩
    · intro hm
      rw [spin_ready] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hc := spin_move_root po1
        rw [hm] at hc
        cases hc
      · rw [spin_move_child po1] at hm; cases hm
    · exact (allEnd?_fault hn hi).2 s

end FVM.Tests.Concurrency.Pool.FairMeasure
