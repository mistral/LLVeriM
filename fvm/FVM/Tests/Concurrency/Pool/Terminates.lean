import FVM.Tests.Concurrency.Pool.Toy
import FVM.Libraries.Concurrency.Pool.Terminates

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Terminates`

On the toy pool (`FVM.Tests.Concurrency.Pool.Toy`), whose steps read no oracle, and on small
programs of this file: a countdown, a thread that reads its oracle, a thread whose step diverges:

- two threads that each store once terminate at every pool oracle, by the check over every
  interleaving at each oracle;
- the spin wait of the `Fair` tests (the main thread sets a flag, thread `[0]` spins on it) does not
  terminate at every scheduler: the scheduler that always picks the second ready thread is an
  infinite run; it terminates at a schedule that runs the main thread first (one oracle), and with
  the blocking wait of `progB` it terminates at every oracle;
- two threads blocked on flags nobody sets: the pool stops with both blocked, a deadlock, bad for
  `Out.Bad`; a classifier that counts only faults bad accepts it, since a deadlock is a halt;
- fairness: termination at every oracle gives fair termination; the spin wait terminates at every
  schedule weakly fair under the criterion that selects every thread (proved here, through
  `fair_of_spin`), and its starving run is not weakly fair under that criterion; under the
  criterion that selects no thread, the starving run refutes fair termination;
- the measure rule on a one-thread countdown, and on two countdowns with the sum of the threads'
  own measures, which every move of either thread decreases;
- the thread oracles: a thread that finishes at its oracle's answer `0` and fails at `1`
  terminates at every scheduler with the zero thread oracles, not at every pool oracle;
- a thread whose step diverges: the pool step diverges with it, which refutes termination even
  when no end counts as bad;
- a process that ends with its main thread: with a main thread that just finishes beside thread
  `[0]` spinning, the run goes on, and no predicate on ends gives termination, not even the fair
  one; with a blocking wait, a main thread that just finishes leaves thread `[0]` blocked, a stop
  that `Out.Bad` counts bad; with the main thread's end raised as an error (`exitAtEnd`, the toy's
  `trap` standing for an exit), the run ends there: at a scheduler that runs the main thread, at
  every schedule weakly fair to every thread, and at every pool oracle when the other thread is
  blocked, while a scheduler that always picks the spinning thread still gives an infinite run, so
  the run does not terminate at every pool oracle;
- the language's kinds of the pool's faults: the usual bad ends read the program's kinds
  (`Prog.poolKinds`). Under kinds that make a bad join a `trap` (`progJ`), a main thread that joins
  itself ends the run at that fault, an end that is not bad, so the run terminates at every pool
  oracle; under the default kinds the same end is bad, and every fault of the pool is
  (`Out.bad_default_iff`). A join of a detached thread that waits for good on a flag nobody sets
  ends the run at the join (`joinDetached`): under the same kinds and the blocking wait (`progBJ`)
  the run terminates at every pool oracle, and under the default kinds it does not;
- the bad ends by kind (`Out.BadByKind`) judge a thread error by the program's classifier: under a
  classifier that calls the exit `trap` (`exitKind`), a main thread that exits beside a blocked
  thread ends a run that terminates at every pool oracle, and under the default classifier, which
  calls the exit `ub`, the same run does not; they read the kinds of the pool's faults too, and
  are the usual bad ends at the predicate that picks the errors of a kind other than `trap`.
-/

namespace FVM.Tests.Concurrency.Pool.Terminates

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy FVM.Tests.Core.Memory.Toy

/-- The usual bad ends at the kinds of the pool's faults of program `p`, every thread error counted
bad. -/
abbrev bad (p : Prog TM TM TErr Nat Ctl Nat Unit) : Out TM TM TErr Nat Ctl Nat → Prop :=
  Out.Bad (fun _ => True) p.poolKinds

/-! ## Two threads that store -/

/-- Two threads that each store once. -/
def two : Cfg TM TM Nat Ctl Nat := start [[.st 2 1], [.st 3 1]]

-- every interleaving ends within 10 moves at the zero oracles
#guard allEnd? prog (orc []) (bad prog) 10 two
-- and not within 3: the check fails when its fuel runs out
#guard !allEnd? prog (orc []) (bad prog) 3 two

/-- **Two threads that store terminate at every pool oracle.** -/
theorem two_terminates : PoolTerminates prog (bad prog) two :=
  poolTerminates_of_check fun _ => ⟨10, rfl⟩

/-- Termination with fewer ends counted bad. -/
example : PoolTerminates prog (Out.Bad (fun _ => False) prog.poolKinds) two :=
  two_terminates.mono fun o h => by
    rcases o with ⟨⟨_, _ | _ | _⟩ | ⟨⟩, _⟩ <;> first | exact h | trivial

/-- Termination at every oracle gives fair termination, under every criterion. -/
example : PoolTerminatesFair Criterion.all prog (bad prog) two := two_terminates.fair _

/-- At one oracle, termination is a run that halts with an end that is not bad. -/
example : ∃ l o, run prog (orc []) two = .ret l o ∧ ¬ bad prog o :=
  poolTerminatesAt_iff_run.mp (two_terminates _)

/-! ## A spin wait -/

/-- The main thread sets the flag (cell 2); thread `[0]` waits for it. -/
def spin : Cfg TM TM Nat Ctl Nat := start [[.st 2 1], [.wait 2]]

/-- The scheduler that always answers `1`: the second ready thread. -/
def po1 : POrc := ⟨fun _ => Orc.zero, fun _ => 1⟩

/-- Always picking thread `[0]` is an infinite run that stays at the start. -/
theorem spin_isRun : IsRun prog po1 (fun _ => spin) (fun _ => []) := fun _ => rfl

/-- **The spin wait does not terminate at every scheduler.** -/
theorem spin_not_terminates : ¬ PoolTerminates prog (bad prog) spin :=
  not_poolTerminates_of_isRun (r := fun _ => spin) spin_isRun

/-- Nor at the scheduler that starves the main thread. -/
example : ¬ PoolTerminatesAt prog po1 (bad prog) spin :=
  not_poolTerminatesAt_of_isRun (r := fun _ => spin) spin_isRun

-- the check over every interleaving fails: one of them never ends
#guard !allEnd? prog (orc []) (bad prog) 30 spin

/-- **At a schedule that runs the main thread first, the spin wait terminates**: its executable run
ends, every thread finished. -/
example : PoolTerminatesAt prog (orc [0, 1, 1]) (bad prog) spin :=
  poolTerminatesAt_of_runEnd? (fuel := 10) rfl (by decide)

/-- **With a blocking wait it terminates at every oracle**: a thread blocked on the flag is not
ready, so no scheduler picks it before the main thread sets the flag. -/
theorem spinB_terminates : PoolTerminates progB (bad progB) spin :=
  poolTerminates_of_check fun _ => ⟨10, rfl⟩

/-- The infinite run is unique: the pool step is a function. -/
example : ∀ _ : Nat, spin = spin ∧ ([] : List (Ev Nat Unit)) = [] :=
  spin_isRun.unique spin_isRun rfl

/-- **Under the criterion that selects no thread, every schedule is fair**, so the starving run
refutes fair termination. -/
example : ¬ PoolTerminatesFair Criterion.none prog (bad prog) spin :=
  not_poolTerminatesFair_of_isRun (r := fun _ => spin) spin_isRun (weakFair_none _ _)

/-- **Under the criterion that selects every thread, the starving run is not weakly fair**: the
main thread is ready at every step and never scheduled. -/
theorem spin_unfair : ¬ FairRuns Criterion.all prog po1 spin := fun h => by
  obtain ⟨m, -, hm⟩ := h (fun _ => spin) (fun _ => []) rfl spin_isRun .root
    ⟨0, fun _ _ => ⟨by show spin.ready Tid.root = true; rfl, trivial⟩⟩ 0
  simp only [IsRun.sched, po1] at hm
  revert hm
  decide

/-! ## Fair termination that fairness decides -/

/-- **Fair termination of a configuration that one thread keeps as it is**: at `k`, exactly the
threads `i` and `j` can move; a move of `j` leaves `k` as it is, without events, and a move of `i`
ends the run with an end that is not bad or leads to a configuration from which every interleaving
ends (the test of `allEnd?` on one move). A schedule that never picks `i` stays at `k` with `i`
ready, so it is not weakly fair to `i`; a weakly fair one picks `i`, and the run terminates. The
library has no rule for fair termination: this one serves the tests. -/
theorem fair_of_spin {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M}
    {bad : Out σ μ ε E C R → Prop} [DecidablePred bad] {k : Cfg σ μ E C R} {i j : Tid}
    (hr : k.readyList = [i, j]) (hj : ∀ po, move p po k j = some (.ret [] (.ok (), k)))
    (hi : ∀ po, ∃ fuel, (match move p po k i with
      | some (.ret _ (.ok (), k')) => allEnd? p po bad fuel k'
      | some (.ret _ (.error f, k')) => !decide (bad (.error (i, f), k'))
      | _ => false) = true) :
    PoolTerminatesFair Criterion.all p bad k := by
  intro po hf
  have hpick : ∀ n, k.pick (po.sched n) = some i ∨ k.pick (po.sched n) = some j := by
    intro n
    simp only [Cfg.pick, hr, List.length_cons, List.length_nil]
    rcases Nat.mod_two_eq_zero_or_one (po.sched n) with h | h <;> simp [h]
  have hstep : ∀ n, k.pick (po.sched n) = some j →
      poolStep p po (n, k) = .ret [] (.inl (n + 1, k)) := by
    intro n hp
    simp [poolStep, hp, hj, onMove, hr, T.map_ret]
  have hT : ∀ n, k.pick (po.sched n) = some i →
      (toTStep (poolStep p po)).Terminates bad (n, k) := by
    intro n hN
    obtain ⟨fuel, hc⟩ := hi po
    cases hm : move p po k i with
    | none => rw [hm] at hc; cases hc
    | some x =>
      cases x with
      | div s => rw [hm] at hc; cases hc
      | ret l y =>
        obtain ⟨res, k'⟩ := y
        rw [hm] at hc
        cases res with
        | error f =>
          exact TStep.terminates_of_ret (es := l) (r := (.error (i, f), k'))
            (by simp [toTStep, poolStep, hN, hm, onMove, T.map_ret]) (by simpa using hc)
        | ok u =>
          cases u
          have hA := allEnd_of_check hc
          by_cases he : k'.readyList.isEmpty
          · refine TStep.terminates_of_ret (es := l) (r := (.ok (), k'))
              (by simp [toTStep, poolStep, hN, hm, onMove, he, T.map_ret]) ?_
            cases hA with
            | intro stop _ _ _ => exact stop (List.isEmpty_iff.mp he)
          · exact TStep.Terminates.step (es := l)
              (by simp [toTStep, poolStep, hN, hm, onMove, he, T.map_ret]) (hA.terminates (n + 1))
  by_cases hex : ∃ n, k.pick (po.sched n) = some i
  · obtain ⟨N, hN⟩ := hex
    have hback : ∀ d, d ≤ N → (toTStep (poolStep p po)).Terminates bad (N - d, k) := by
      intro d
      induction d with
      | zero => intro _; exact hT N hN
      | succ d ih =>
        intro hd
        rcases hpick (N - (d + 1)) with h | h
        · exact hT _ h
        · have e : N - (d + 1) + 1 = N - d := by omega
          exact TStep.Terminates.step (es := []) (by simp [toTStep, hstep _ h, e]) (ih (by omega))
    have h0 := hback N (Nat.le_refl _)
    rw [Nat.sub_self] at h0
    exact h0
  · have hrun : IsRun p po (fun _ => k) (fun _ => []) :=
      fun n => hstep n ((hpick n).resolve_left fun h => hex ⟨n, h⟩)
    have hready : k.ready i = true := by
      have hm : i ∈ k.readyList := by rw [hr]; exact List.mem_cons_self ..
      exact (List.mem_filter.mp hm).2
    obtain ⟨m, -, hm⟩ := hf (fun _ => k) (fun _ => []) rfl hrun i
      ⟨0, fun _ _ => ⟨hready, trivial⟩⟩ 0
    exact (hex ⟨m, hm⟩).elim

/-- **The spin wait terminates at every schedule weakly fair to every thread**: such a schedule
runs the main thread, which stays ready while thread `[0]` spins, and once the flag is set every
interleaving ends. It does not terminate at every pool oracle (`spin_not_terminates`), so the
criterion decides. -/
theorem spin_fair : PoolTerminatesFair Criterion.all prog (bad prog) spin :=
  fair_of_spin (i := .root) (j := Tid.root.child 0) rfl (fun _ => rfl) fun _ => ⟨10, rfl⟩

/-! ## A deadlock -/

/-- Two threads blocked on flags (cells 2 and 3) that nobody sets. -/
def dead : Cfg TM TM Nat Ctl Nat := start [[.wait 2], [.wait 3]]

-- the pool stops within 5 steps, both threads unfinished
#guard (runEnd? progB (orc []) 5 dead).map (fun o => (o.1.isOk, o.2.allDone)) = some (true, false)

/-- **A deadlock is a bad end for `Out.Bad`**: the run stops with both threads blocked. -/
theorem dead_not_terminates : ¬ PoolTerminates progB (bad progB) dead :=
  not_poolTerminates_of_runEnd? (po := orc []) (fuel := 5) rfl (by decide)

/-- **A deadlock is a halt**: counting only faults bad, the pool terminates at every oracle. -/
theorem dead_halts : PoolTerminates progB (fun o => o.1.isOk = false) dead :=
  poolTerminates_of_check fun _ => ⟨10, rfl⟩

/-! ## The measure rule -/

/-- A one-thread countdown: control `c` counts down to `0`, then the thread finishes. -/
def down : Prog Unit Unit Unit Nat Nat Nat Unit :=
  { L := Lens.self Unit, step := fun _ c => pure (if c = 0 then .done 0 else .cont (c - 1)) }

/-- One countdown thread at the root, at control `c`. -/
def downAt (c : Nat) : Cfg Unit Unit Nat Nat Nat :=
  { mem := (), thr := [{ id := .root, st := (), status := .run c }] }

/-- The countdown thread finished. -/
def downDone : Cfg Unit Unit Nat Nat Nat :=
  { mem := (), thr := [{ id := .root, st := (), status := .done 0 }] }

/-- The countdown's measure: the control plus one while it runs, `0` once it has finished. -/
def downMeasure (k : Cfg Unit Unit Nat Nat Nat) : Nat :=
  match k.thr with
  | [{ status := .run c, .. }] => c + 1
  | _ => 0

theorem down_move (po : POrc) (c : Nat) :
    move down po (downAt c) .root =
      some (.ret [] (.ok (), if c = 0 then downDone else downAt (c - 1))) := by
  cases c <;> rfl

/-- **The countdown terminates at every oracle, by the measure rule.** -/
theorem down_terminates (c : Nat) :
    PoolTerminates down (Out.Bad (fun _ => True) down.poolKinds) (downAt c) := by
  intro po
  refine (allEnd_of_measure_nat (fun k => (∃ c, k = downAt c) ∨ k = downDone) downMeasure
    ?_ ?_ ?_ ?_ _ (.inl ⟨c, rfl⟩)).terminatesAt
  · rintro k (⟨c, rfl⟩ | rfl) h
    · cases h
    · decide
  · rintro k i l k' (⟨c, rfl⟩ | rfl) hi hm
    · have hr : (downAt c).readyList = [.root] := rfl
      rw [hr, List.mem_singleton] at hi
      subst hi
      rw [down_move] at hm
      cases hm
      cases c with
      | zero => exact ⟨.inr rfl, by decide⟩
      | succ n => exact ⟨.inl ⟨n, rfl⟩, by simp [downMeasure, downAt]⟩
    · cases hi
  · rintro k i l f k' (⟨c, rfl⟩ | rfl) hi hm
    · have hr : (downAt c).readyList = [.root] := rfl
      rw [hr, List.mem_singleton] at hi
      subst hi
      rw [down_move] at hm
      cases hm
    · cases hi
  · rintro k i s (⟨c, rfl⟩ | rfl) hi hm
    · have hr : (downAt c).readyList = [.root] := rfl
      rw [hr, List.mem_singleton] at hi
      subst hi
      rw [down_move] at hm
      cases hm
    · cases hi

/-- Two countdown threads: the main thread at control `a` and thread `[0]` at `b`, `none` for a
thread that has finished. -/
def downTwo (a b : Option Nat) : Cfg Unit Unit Nat Nat Nat :=
  { mem := (), thr := [
      { id := .root, st := (), status := match a with | some c => .run c | none => .done 0 },
      { id := Tid.root.child 0, st := (),
        status := match b with | some c => .run c | none => .done 0 }] }

/-- The sum of the threads' own measures: each running thread's control plus one. -/
def downTwoMeasure (k : Cfg Unit Unit Nat Nat Nat) : Nat :=
  (k.thr.map fun th => match th.status with | .run c => c + 1 | _ => 0).sum

theorem downTwo_ready (a b : Option Nat) : (downTwo a b).readyList =
    (if a.isSome then [.root] else []) ++ (if b.isSome then [Tid.root.child 0] else []) := by
  cases a <;> cases b <;> rfl

theorem downTwo_mem_ready {a b : Option Nat} {i : Tid} (h : i ∈ (downTwo a b).readyList) :
    (i = .root ∧ ∃ c, a = some c) ∨ (i = Tid.root.child 0 ∧ ∃ c, b = some c) := by
  rw [downTwo_ready] at h
  cases a <;> cases b <;> simp at h <;> simp_all

theorem downTwo_move_root (po : POrc) (c : Nat) (b : Option Nat) :
    move down po (downTwo (some c) b) .root =
      some (.ret [] (.ok (), downTwo (if c = 0 then none else some (c - 1)) b)) := by
  cases c <;> cases b <;> rfl

theorem downTwo_move_kid (po : POrc) (a : Option Nat) (c : Nat) :
    move down po (downTwo a (some c)) (Tid.root.child 0) =
      some (.ret [] (.ok (), downTwo a (if c = 0 then none else some (c - 1)))) := by
  cases c <;> cases a <;> rfl

/-- **Two countdowns terminate at every oracle, by the measure rule with the sum of the threads'
own measures**: every move of either thread decreases it, in every interleaving. -/
theorem downTwo_terminates (a b : Option Nat) :
    PoolTerminates down (Out.Bad (fun _ => True) down.poolKinds) (downTwo a b) := by
  intro po
  refine (allEnd_of_measure_nat (fun k => ∃ a b, k = downTwo a b) downTwoMeasure
    ?_ ?_ ?_ ?_ _ ⟨a, b, rfl⟩).terminatesAt
  · rintro k ⟨a, b, rfl⟩ h
    rw [downTwo_ready] at h
    cases a <;> cases b <;> simp at h <;> decide
  · rintro k i l k' ⟨a, b, rfl⟩ hi hm
    rcases downTwo_mem_ready hi with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩
    · rw [downTwo_move_root] at hm
      cases hm
      refine ⟨⟨_, _, rfl⟩, ?_⟩
      cases c <;> cases b <;> simp [downTwoMeasure, downTwo]
    · rw [downTwo_move_kid] at hm
      cases hm
      refine ⟨⟨_, _, rfl⟩, ?_⟩
      cases c <;> cases a <;> simp [downTwoMeasure, downTwo]
  · rintro k i l f k' ⟨a, b, rfl⟩ hi hm
    rcases downTwo_mem_ready hi with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩
    · rw [downTwo_move_root] at hm; cases hm
    · rw [downTwo_move_kid] at hm; cases hm
  · rintro k i s ⟨a, b, rfl⟩ hi hm
    rcases downTwo_mem_ready hi with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩
    · rw [downTwo_move_root] at hm; cases hm
    · rw [downTwo_move_kid] at hm; cases hm

/-! ## A thread that reads its oracle -/

/-- One thread that reads its oracle's first internal answer: it finishes at `0` and fails at any
other answer. -/
def chooser : Prog Unit Unit Unit Nat Nat Nat Unit :=
  { L := Lens.self Unit, step := fun _ _ => do
      let o ← read
      if o.int 0 = 0 then pure (.done 0) else throw () }

/-- The pool oracle whose thread oracles answer `1` everywhere. -/
def poOne : POrc := ⟨fun _ => ⟨fun _ => 1, fun _ => 1⟩, fun _ => 0⟩

/-- At the zero thread oracles, the run terminates at every scheduler. -/
example (s : Nat → Nat) :
    PoolTerminatesAt chooser ⟨fun _ => Orc.zero, s⟩ (Out.Bad (fun _ => True) chooser.poolKinds)
      (downAt 0) :=
  (allEnd_of_check (fuel := 2) rfl).terminatesAt

/-- **Termination at every pool oracle reads every thread oracle**: at one whose thread oracles
answer `1`, the thread fails, a bad end. -/
theorem chooser_not_terminates :
    ¬ PoolTerminates chooser (Out.Bad (fun _ => True) chooser.poolKinds) (downAt 0) :=
  not_poolTerminates_of_runEnd? (po := poOne) (fuel := 2) rfl (by decide)

/-! ## A thread step that diverges -/

/-- One thread whose step never returns. -/
def diverger : Prog Unit Unit Unit Nat Nat Nat Unit :=
  { L := Lens.self Unit, step := fun _ _ => fun _ => ExceptT.mk fun _ => .div Str.empty }

/-- **A thread step that diverges is a divergence of the pool**, whatever end counts as bad. -/
example : ¬ PoolTerminatesAt diverger (orc []) (fun _ => False) (downAt 0) :=
  not_poolTerminatesAt_of_div rfl

/-! ## A process that ends with its main thread -/

/-- The main thread ends at once; thread `[0]` waits for cell 3, which nobody sets. -/
def orphan : Cfg TM TM Nat Ctl Nat := start [[], [.wait 3]]

/-- One pool step of `prog` at the scheduler that always answers `0`: its events and the next
configuration (the same one when the run ends there). -/
def stepAt0 (x : Nat × Cfg TM TM Nat Ctl Nat) : List (Ev Nat Unit) × Cfg TM TM Nat Ctl Nat :=
  match poolStep prog (orc []) x with
  | .ret l (.inl (_, k)) => (l, k)
  | _ => ([], x.2)

/-- The run that finishes the main thread first, then spins thread `[0]` alone. -/
def orphanRun (n : Nat) : Cfg TM TM Nat Ctl Nat := if n = 0 then orphan else (stepAt0 (0, orphan)).2

/-- **The run does not stop when the main thread finishes**: thread `[0]` spins on, forever. -/
theorem orphan_isRun :
    IsRun prog (orc []) orphanRun fun n => if n = 0 then (stepAt0 (0, orphan)).1 else [] := by
  intro n
  cases n <;> rfl

/-- **So no predicate on ends gives termination, not even the fair one**: the run is weakly fair
to every thread, since after the main thread's end only thread `[0]` can move, and it moves at
every step. -/
example : ¬ PoolTerminatesFair Criterion.all prog (fun _ => False) orphan := by
  refine not_poolTerminatesFair_of_isRun (r := orphanRun) orphan_isRun ?_
  intro t ⟨n, hn⟩ m
  refine ⟨m + n + 1, by omega, ?_⟩
  have h := (hn (m + n + 1) (by omega)).1
  have hr : orphanRun (m + n + 1) = (stepAt0 (0, orphan)).2 := by simp [orphanRun]
  simp only [IsRun.en, hr] at h
  simp only [IsRun.sched, hr]
  have hl : (stepAt0 (0, orphan)).2.readyList = [Tid.root.child 0] := by decide
  have hmem : t ∈ (stepAt0 (0, orphan)).2.readyList := by
    unfold Cfg.readyList
    rw [List.mem_filter]
    refine ⟨?_, h⟩
    unfold Cfg.ready at h
    cases hg : (stepAt0 (0, orphan)).2.get t with
    | none => rw [hg] at h; cases h
    | some th => exact List.mem_map.mpr ⟨th, Cfg.get_mem hg, Cfg.get_id hg⟩
  rw [hl, List.mem_singleton] at hmem
  subst hmem
  rfl

/-- The toy language whose process ends with its main thread, over `q`: past its last instruction,
the main thread raises the error `trap`, the toy's stand-in for an exit, instead of finishing. -/
def exitAtEnd (q : Prog TM TM TErr Nat Ctl Nat Unit) : Prog TM TM TErr Nat Ctl Nat Unit :=
  { q with step := fun i c =>
      if i = .root ∧ c.code.length ≤ c.pc then throw .trap else q.step i c }

/-- The bad ends of a language whose exit is the error `trap`: every other thread error, at the
kinds of the pool's faults of program `p`. -/
abbrev badX (p : Prog TM TM TErr Nat Ctl Nat Unit) : Out TM TM TErr Nat Ctl Nat → Prop :=
  Out.Bad (fun e => e ≠ .trap) p.poolKinds

/-- **The exit ends the run**: at the scheduler that runs the main thread first, its exit faults,
thread `[0]` still spinning, an end that is not bad. -/
example : PoolTerminatesAt (exitAtEnd prog) (orc []) (badX (exitAtEnd prog)) orphan :=
  poolTerminatesAt_of_runEnd? (fuel := 2) rfl (by decide)

/-- **The exit does not give termination at every pool oracle**: the scheduler that always picks
thread `[0]` never lets the main thread exit. -/
theorem orphan_exit_not_terminates :
    ¬ PoolTerminates (exitAtEnd prog) (badX (exitAtEnd prog)) orphan :=
  not_poolTerminates_of_isRun (r := fun _ => orphan) (po := po1) fun _ => rfl

/-- **It gives fair termination under the criterion that selects every thread**: a weakly fair
schedule runs the main thread, which stays ready while thread `[0]` spins, and its exit ends the
run. -/
theorem orphan_exit_fair :
    PoolTerminatesFair Criterion.all (exitAtEnd prog) (badX (exitAtEnd prog)) orphan :=
  fair_of_spin (i := .root) (j := Tid.root.child 0) rfl (fun _ => rfl) fun _ => ⟨0, rfl⟩

/-- **With a blocking wait, a main thread that just finishes leaves thread `[0]` blocked**: the
pool stops with it unfinished, bad for `Out.Bad`. -/
theorem orphanB_not_terminates : ¬ PoolTerminates progB (bad progB) orphan :=
  not_poolTerminates_of_runEnd? (po := orc []) (fuel := 5) rfl (by decide)

/-- **With the exit, termination at every pool oracle holds**: the main thread exits whenever it is
picked, and thread `[0]` can only block. -/
theorem orphanB_exit_terminates :
    PoolTerminates (exitAtEnd progB) (badX (exitAtEnd progB)) orphan :=
  poolTerminates_of_check fun _ => ⟨10, rfl⟩

/-! ## The language's kinds of the pool's faults -/

/-- The toy, for a language whose definition makes a bad join a defined error, which ends the run:
a join fault is of kind `trap`. -/
def progJ : Prog TM TM TErr Nat Ctl Nat Unit :=
  { prog with poolKinds := { join := fun _ => .trap } }

/-- The main thread joins the thread its register `1` names, itself: a bad join. -/
def selfJoin : Cfg TM TM Nat Ctl Nat := start [[.join 0 1]]

-- the run ends in the join fault, an end that is not bad at `progJ`'s kinds and bad at the default
-- kinds; the run is the same under both programs, since no move reads the kinds
#guard (runEnd? progJ (orc []) 2 selfJoin).map (fun o =>
    (match o.1 with | .error (i, .join t _) => i == .root && t == .root | _ => false,
      decide (bad progJ o), decide (bad prog o))) = some (true, false, true)

/-- **Under kinds that make a bad join a trap, a run that ends at a bad join terminates**: the
language's kinds decide that end, not bad for `Out.Bad`, at every pool oracle. -/
theorem selfJoin_terminates : PoolTerminates progJ (bad progJ) selfJoin :=
  poolTerminates_of_check fun _ => ⟨2, rfl⟩

/-- **Under the default kinds, the same end is bad**: the run refutes termination. -/
theorem selfJoin_not_terminates : ¬ PoolTerminates prog (bad prog) selfJoin :=
  not_poolTerminates_of_runEnd? (po := orc []) (fuel := 2) rfl (by decide)

/-- **Under the default kinds, every fault of the pool is bad** (`Out.bad_default_iff`): a join
fault, whatever the predicate on thread errors. -/
example (i t : Tid) (why : JoinFail) (k : Cfg TM TM Nat Ctl Nat) :
    Out.Bad (fun _ : TErr => False) {} (.error (i, .join t why), k) :=
  Out.bad_default_iff.mpr trivial

/-- `progJ`'s kinds with the blocking wait of `progB`. -/
def progBJ : Prog TM TM TErr Nat Ctl Nat Unit :=
  { progB with poolKinds := { join := fun _ => .trap } }

/-- The main thread detaches a thread that waits for good on a cell nobody sets, then joins it. -/
def joinDetached : Cfg TM TM Nat Ctl Nat := start [[.spawn 2 [.wait 3], .detach 2, .join 0 2]]

/-- **A join of a detached thread that never finishes ends the run at the join, of the language's
kind**: under kinds that make a bad join a trap, that end is not bad, and the run terminates at
every pool oracle, though the detached thread never finishes. -/
theorem joinDetached_terminates : PoolTerminates progBJ (bad progBJ) joinDetached :=
  poolTerminates_of_check fun _ => ⟨10, rfl⟩

/-- **Under the default kinds, the same end is bad.** -/
theorem joinDetached_not_terminates : ¬ PoolTerminates progB (bad progB) joinDetached :=
  not_poolTerminates_of_runEnd? (po := orc []) (fuel := 10) rfl (by decide)

/-! ## Thread errors judged by the program's classifier -/

/-- The classifier of a language whose exit is the error `trap`: the exit is of kind `trap`, every
other error `ub`. -/
def exitKind : TErr → ErrKind
  | .trap => .trap
  | _ => .ub

/-- `exitAtEnd q` with its exit classified by `exitKind`. -/
def exitAtEndK (q : Prog TM TM TErr Nat Ctl Nat Unit) : Prog TM TM TErr Nat Ctl Nat Unit :=
  { exitAtEnd q with kind := exitKind }

-- the bad ends by kind read the program's classifier: the exit's fault is not bad under
-- `exitKind`, and bad under the default classifier, which calls every error `ub`
#guard (runEnd? (exitAtEndK prog) (orc []) 2 orphan).map (fun o =>
    (decide (Out.BadByKind (exitAtEndK prog) o), decide (Out.BadByKind (exitAtEnd prog) o))) =
  some (false, true)

/-- **Under a classifier that calls the exit `trap`, the exit ends a run that terminates at every
pool oracle**: the bad ends by kind judge the thread error by the program's classifier, as `badX`
does by a predicate of its own. -/
theorem orphanB_exitK_terminates :
    PoolTerminates (exitAtEndK progB) (Out.BadByKind (exitAtEndK progB)) orphan :=
  poolTerminates_of_check fun _ => ⟨10, rfl⟩

/-- **Under the default classifier, the exit is `ub`, a bad end**: the same run refutes
termination. -/
theorem orphanB_exit_not_terminates_byKind :
    ¬ PoolTerminates (exitAtEnd progB) (Out.BadByKind (exitAtEnd progB)) orphan :=
  not_poolTerminates_of_runEnd? (po := orc []) (fuel := 5) rfl (by decide)

/-- **The bad ends by kind read the kinds of the pool's faults too**: under kinds that make a bad
join a trap, the self-join's run terminates. -/
example : PoolTerminates progJ (Out.BadByKind progJ) selfJoin :=
  poolTerminates_of_check fun _ => ⟨2, rfl⟩

/-- **Under the default classifier, the bad ends by kind are the usual ones with every thread error
bad** (`Out.badByKind_iff_of_ne_trap`). -/
example (o : Out TM TM TErr Nat Ctl Nat) : Out.BadByKind prog o ↔ bad prog o :=
  Out.badByKind_iff_of_ne_trap fun _ h => by cases h

/-- **They are the usual ones at the predicate that picks the errors of a kind other than `trap`**
(`Out.badByKind_iff`): for `exitKind`, every error but the exit, `badX`'s predicate. -/
example (o : Out TM TM TErr Nat Ctl Nat) :
    Out.BadByKind (exitAtEndK prog) o ↔ badX (exitAtEndK prog) o := by
  rw [Out.badByKind_iff]
  have : (fun e => (exitKind e).allowedTerm = false) = fun e => e ≠ .trap := by
    funext e; cases e <;> simp [exitKind, ErrKind.allowedTerm]
  exact Iff.of_eq (congrArg (fun b => Out.Bad b _ o) this)

end FVM.Tests.Concurrency.Pool.Terminates
