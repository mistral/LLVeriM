import FVM.Tests.Concurrency.Pool.Toy
import FVM.Libraries.Concurrency.Pool.Fair

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Fair`

A spin-wait on the toy pool: the main thread sets a flag, thread `[0]` spins until it sees it.
Under the schedule that always picks the second ready thread while both can move, thread `[0]`
spins without an event and the pool never stops; under round robin it stops. The first schedule is
an infinite run (`IsRun`) on which thread `[0]` is stalled (`ThreadStalled`) and the main thread
starves, a schedule that is not weakly fair. Fairness under two criteria on concrete schedules:
always one thread, and round robin, strongly fair under `all`.
-/

namespace FVM.Tests.Concurrency.Pool.Fair

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy FVM.Tests.Core.Memory.Toy

/-- The main thread sets the flag (cell 2); thread `[0]` waits for it. -/
def spin : Cfg TM TM Nat Ctl Nat := start [[.st 2 1], [.wait 2]]

/-- The configuration after `n` scheduler-driven steps, if the pool is still going. -/
def after (n : Nat) (sch : Nat → Nat) : Option (Cfg TM TM Nat Ctl Nat) :=
  match runN prog ⟨fun _ => Orc.zero, sch⟩ n (0, spin) with
  | .ret _ (.inl (_, k)) => some k
  | _ => none

/-- The trace of `n` scheduler-driven steps. -/
def trace (n : Nat) (sch : Nat → Nat) : List (Ev Nat Unit) :=
  match runN prog ⟨fun _ => Orc.zero, sch⟩ n (0, spin) with
  | .ret l _ => l
  | .div _ => []

-- always picking the second ready thread: thread `[0]` spins, 100 steps, still going, no event
#guard (after 100 fun _ => 1).isSome
#guard trace 100 (fun _ => 1) = []
#guard ((after 100 fun _ => 1).map fun k => k.thr.map explore.results) = some [none, none]
-- round robin: the pool stops within a few steps, both threads finished
#guard (after 5 fun n => n % 2).isNone
#guard runOut 5 [0, 1, 1] spin = some [some 0, some 0]

/-- The schedule that always runs thread 1 is weakly fair under the criterion `none`, though not
under `all`. -/
example : WeakFair Criterion.none (fun _ => some 1) (fun _ t => t = 0) := weakFair_none _ _

/-- Round robin over two threads, both always enabled, is strongly fair under `all`. -/
theorem roundRobin_strong :
    StrongFair Criterion.all (fun n => some (n % 2)) (fun _ t => t < 2) := by
  intro t ht n
  obtain ⟨m, -, hm, -⟩ := ht 0
  refine ⟨2 * n + t, by omega, ?_⟩
  show some ((2 * n + t) % 2) = some t
  congr 1
  omega

/-- Hence weakly fair (`StrongFair.toWeak`). -/
example : WeakFair Criterion.all (fun n => some (n % 2)) (fun _ t => t < 2) :=
  roundRobin_strong.toWeak

/-- A schedule that always runs thread 1 is not weakly fair for thread 0 always enabled. -/
example : ¬ WeakFair Criterion.all (fun _ => some 1) (fun _ t => t = 0) := by
  intro h
  obtain ⟨m, -, hm⟩ := h 0 ⟨0, fun _ _ => ⟨rfl, trivial⟩⟩ 0
  cases hm

/-! ## The spin-wait's infinite run -/

/-- The scheduler that always answers `1`: the second ready thread. -/
def po1 : POrc := ⟨fun _ => Orc.zero, fun _ => 1⟩

/-- **Always picking thread `[0]` is an infinite run** that stays at the start: it reads the flag,
sees 0 and stays where it is. -/
theorem spin_isRun : IsRun prog po1 (fun _ => spin) (fun _ => []) := fun _ => rfl

/-- The pool's run diverges, with a stream that begins with the run's (empty) events. -/
example : ∃ s, run prog po1 spin = .div s := spin_isRun.run_div

/-- **Thread `[0]` is stalled**: scheduled at every step, and no step emits. -/
example :
    ThreadStalled (IsRun.sched po1 fun _ => spin) (stepEmits fun _ => ([] : List (Ev Nat Unit))) [0] :=
  ⟨fun n => ⟨n, Nat.le_refl n, rfl⟩, ⟨0, fun _ _ _ h => h rfl⟩⟩

/-- The pool is stalled, so some thread is (`IsRun.exists_threadStalled_emits`, with no bound on
the threads). -/
example : ∃ t,
    ThreadStalled (IsRun.sched po1 fun _ => spin) (stepEmits fun _ => ([] : List (Ev Nat Unit))) t :=
  spin_isRun.exists_threadStalled_emits ⟨0, fun _ _ h => h rfl⟩

/-- **The run starves the main thread**, which can always move: not weakly fair. -/
example : ¬ WeakFair Criterion.all (IsRun.sched po1 fun _ => spin) (IsRun.en fun _ => spin) := by
  intro h
  obtain ⟨m, -, hm⟩ := h [] ⟨0, fun _ _ => ⟨rfl, trivial⟩⟩ 0
  cases hm

end FVM.Tests.Concurrency.Pool.Fair
