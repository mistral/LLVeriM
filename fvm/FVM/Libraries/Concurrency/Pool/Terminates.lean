import FVM.Libraries.Concurrency.Pool.Fair
import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Core.Trace.StepTermination

/-!
# Termination of pool runs

The pool's run from a configuration *terminates* at a pool oracle when it halts with an end that a
language does not count as bad (docs: pool, "Termination of pool runs"). The pool step `poolStep`
is a step into the trace base on a step index and a configuration, which the trace layer reads as
an event step (`toTStep`: a thread step that diverges is read as a silent step to the same state,
so it is a divergence of the pool), and termination is the trace layer's `TStep.Terminates` on it.
Holds:

1. **The judgement.** `PoolTerminatesAt p po bad k`: at the pool oracle `po`, the run from `k`
   halts with an end (`Out`) that `bad` does not pick; it is exactly a run `run p po k` that halts
   with such an end (`poolTerminatesAt_iff_run`). `PoolTerminates p bad k`: the same at every pool
   oracle, so at every scheduler and every thread oracle. A deadlock is a halt, not a divergence:
   when no thread can move, the run ends with `.ok ()`, and `bad` decides. The usual choice is
   `Out.Bad bad p.poolKinds`: a thread error that `bad` picks, a join or barrier fault whose kind
   under the program's kinds of the pool's faults a termination claim does not allow (every kind
   but `trap`, `ErrKind.allowedTerm`; under the default kinds, every join and barrier fault,
   `Out.bad_default_iff`), and a stop at which some thread has not finished (`Cfg.allDone`), a
   deadlock among them. A language that judges its thread errors by their kinds too takes the bad
   ends by kind, `Out.BadByKind p`: every fault whose kind under the program's classifiers
   (`Fault.kind`) a termination claim does not allow, and the same stops; it is `Out.Bad` at the
   predicate that picks the errors whose kind is not `trap` (`Out.badByKind_iff`). The run does not
   stop when the main thread finishes; a language whose process ends with its main thread ends the
   run by a thread error of its own, an exit that `bad` does not pick, or of kind `trap`.
2. **Every interleaving ends** (`AllEnd`): when no thread can move, the stop is not bad; and every
   thread that can move moves without diverging, into a fault that is not bad or a configuration
   from which every interleaving ends. It reads the threads' oracles of `po` and no scheduler's
   answer, so it gives termination at every scheduler with those oracles (`AllEnd.terminatesAt`,
   `AllEnd.sched`). Two ways to prove it: the measure rule (`allEnd_of_measure`), an invariant kept
   by every move and a measure on the whole configuration that every move decreases in a
   well-founded order; and the check over every interleaving (`allEnd?`, executable, sound by
   `allEnd_of_check`), for programs whose interleavings end within a bound.
3. **Refuting termination** needs one oracle: an infinite run (`IsRun`, `Pool.Fair`) refutes it
   (`not_poolTerminates_of_isRun`), as does a run that ends badly (`not_poolTerminatesAt_of_run`),
   found by the executable run `runExec` (`not_poolTerminates_of_runExec`; its end within a fuel,
   `runEnd?`, and `not_poolTerminates_of_runEnd?`), or a first pool step that diverges
   (`not_poolTerminatesAt_of_div`). A spin wait, a thread that keeps stepping until another thread
   writes, may terminate at some schedulers but not at every one: the run at the scheduler that
   always picks it is infinite. A blocking wait (`Wait.cond`) is not ready while its condition is
   false, so a scheduler cannot pick it then.
4. **Fair termination** (`PoolTerminatesFair Cr p bad k`): termination at every oracle whose
   infinite run, if it has one, is weakly fair under the criterion `Cr` (`FairRuns`). Termination
   at every oracle gives it (`PoolTerminates.fair`); a weakly fair infinite run refutes it
   (`not_poolTerminatesFair_of_isRun`). A thread step that diverges is no infinite run of pool
   steps, so fairness does not excuse it: no scheduler interrupts an atomic step.

**Credits.** Fair termination, the termination of every fair computation, follows D. Lehmann, A.
Pnueli and J. Stavi, "Impartiality, Justice and Fairness: The Ethics of Concurrent Termination",
ICALP 1981 (docs: credits, "The pool"); the fairness here is weak fairness, which Lehmann, Pnueli
and Stavi call justice.
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-! ## The judgement -/

/-- **Every thread has finished.** -/
def Cfg.allDone (k : Cfg σ μ E C R) : Bool :=
  k.thr.all fun th => match th.status with
    | .done _ => true
    | _ => false

/-- **The usual bad ends of a pool run**, for a predicate `bad` on the language's thread errors and
the language's kinds `π` of the pool's own faults, a program's `Prog.poolKinds`: a thread error that
`bad` picks; a join fault (by its reason) or a barrier fault whose kind under `π` a termination
claim does not allow (`ErrKind.allowedTerm`: every kind but `trap`); and a stop at which some thread
has not finished, a deadlock among them. Under the default kinds (`PoolKinds.default`) every join
and barrier fault is bad (`Out.bad_default_iff`); a language whose definition makes a bad join or a
barrier fault a defined end gives it the kind `trap`, and a run that ends there terminates. A
language that judges its thread errors by its classifier too takes the bad ends by kind,
`Out.BadByKind`, which is this form at `bad e := (p.kind e).allowedTerm = false`
(`Out.badByKind_iff`). A thread blocked for good when the others have finished counts, a detached
one too. The run does not stop when the main thread finishes: the other threads go on moving. A
language whose process ends with its main thread makes that end a thread error of its own, an exit
raised by the main thread's last step, which `bad` does not pick: that move faults and ends the run,
whatever the other threads are doing. A scheduler that never picks the main thread never reaches
that exit. No default for `π`, since a statement names the kinds it reads: the program's
(`p.poolKinds`) or, at FVM's defaults, `PoolKinds.default` (`Out.bad_default_iff`). -/
def Out.Bad (bad : ε → Prop) (π : PoolKinds) : Out σ μ ε E C R → Prop
  | (.ok (), k) => k.allDone = false
  | (.error (_, .err e), _) => bad e
  | (.error (_, .join _ why), _) => (π.join why).allowedTerm = false
  | (.error (_, .bar _ why), _) => (π.bar why).allowedTerm = false

instance (bad : ε → Prop) [DecidablePred bad] (π : PoolKinds) :
    DecidablePred (Out.Bad (σ := σ) (μ := μ) (E := E) (C := C) (R := R) bad π)
  | (.ok (), k) => inferInstanceAs (Decidable (k.allDone = false))
  | (.error (_, .err e), _) => inferInstanceAs (Decidable (bad e))
  | (.error (_, .join _ why), _) => inferInstanceAs (Decidable ((π.join why).allowedTerm = false))
  | (.error (_, .bar _ why), _) => inferInstanceAs (Decidable ((π.bar why).allowedTerm = false))

/-- **Under the default kinds, every join and barrier fault is a bad end** (`PoolKinds.default`:
none is `trap`), so `Out.Bad bad .default` counts bad a thread error that `bad` picks, every fault
of the pool, and a stop at which some thread has not finished. -/
theorem Out.bad_default_iff {bad : ε → Prop} {o : Out σ μ ε E C R} :
    Out.Bad bad .default o ↔ match o with
      | (.ok (), k) => k.allDone = false
      | (.error (_, .err e), _) => bad e
      | (.error (_, .join _ _), _) => True
      | (.error (_, .bar _ _), _) => True := by
  rcases o with ⟨⟨_, _ | _ | ⟨_, why⟩⟩ | ⟨⟩, _⟩
  · exact Iff.rfl
  · exact iff_true_intro rfl
  · exact iff_true_intro (by cases why <;> rfl)
  · exact Iff.rfl

/-- **The bad ends of a pool run by kind**, for program `p`: a fault whose kind (`Fault.kind`, read
through the program's classifier of thread errors, `Prog.kind`, and its kinds of the pool's faults,
`Prog.poolKinds`) a termination claim does not allow (`ErrKind.allowedTerm`: every kind but
`trap`); and a stop at which some thread has not finished, a deadlock among them. A thread error is
judged as `Out.Bad` judges a join or barrier fault, by its kind, so that a termination claim reads
every fault's kind from the program, as a claim of no undefined behaviour does (`PostUB.Reports`): an exit
that the classifier calls `trap` ends a run that terminates, and an error it calls `ub` a run that
does not. It is `Out.Bad` at the predicate that picks the errors whose kind is not `trap`
(`Out.badByKind_iff`); under a classifier that calls no error `trap`, such as the default one,
every thread error is bad, as for `Out.Bad (fun _ => True)` (`Out.badByKind_iff_of_ne_trap`). -/
def Out.BadByKind (p : Prog σ μ ε E C R M) : Out σ μ ε E C R → Prop
  | (.ok (), k) => k.allDone = false
  | (.error (_, f), _) => (f.kind p.kind p.poolKinds).allowedTerm = false

instance (p : Prog σ μ ε E C R M) :
    DecidablePred (Out.BadByKind (σ := σ) (μ := μ) (E := E) (C := C) (R := R) p)
  | (.ok (), k) => inferInstanceAs (Decidable (k.allDone = false))
  | (.error (_, f), _) =>
    inferInstanceAs (Decidable ((f.kind p.kind p.poolKinds).allowedTerm = false))

/-- **The bad ends by kind are the usual bad ends at the predicate that picks the thread errors of
a kind other than `trap`**, at the program's kinds of the pool's faults. -/
theorem Out.badByKind_iff {p : Prog σ μ ε E C R M} {o : Out σ μ ε E C R} :
    Out.BadByKind p o ↔ Out.Bad (fun e => (p.kind e).allowedTerm = false) p.poolKinds o := by
  rcases o with ⟨⟨_, _ | _ | _⟩ | ⟨⟩, _⟩ <;> exact Iff.rfl

/-- **Under a classifier that calls no thread error `trap`**, such as the default one, every thread
error is a bad end by kind: the bad ends by kind are `Out.Bad (fun _ => True)` at the program's
kinds of the pool's faults. -/
theorem Out.badByKind_iff_of_ne_trap {p : Prog σ μ ε E C R M} (hk : ∀ e, p.kind e ≠ .trap)
    {o : Out σ μ ε E C R} : Out.BadByKind p o ↔ Out.Bad (fun _ => True) p.poolKinds o := by
  rw [Out.badByKind_iff]
  rcases o with ⟨⟨_, e | _ | _⟩ | ⟨⟩, _⟩
  · exact iff_true_intro (Bool.eq_false_iff.mpr fun h => hk e (ErrKind.allowedTerm_iff.mp h))
  all_goals exact Iff.rfl

/-- **The pool's run from `k` terminates at the pool oracle `po`**: the event step read off the
pool step (`toTStep`) halts from step `0` at `k`, with an end that `bad` does not pick. -/
def PoolTerminatesAt (p : Prog σ μ ε E C R M) (po : POrc) (bad : Out σ μ ε E C R → Prop)
    (k : Cfg σ μ E C R) : Prop :=
  (toTStep (poolStep p po)).Terminates bad (0, k)

/-- **The pool's run from `k` terminates at every pool oracle**: every scheduler and every thread
oracle. -/
def PoolTerminates (p : Prog σ μ ε E C R M) (bad : Out σ μ ε E C R → Prop)
    (k : Cfg σ μ E C R) : Prop :=
  ∀ po, PoolTerminatesAt p po bad k

variable {p : Prog σ μ ε E C R M} {po : POrc} {bad : Out σ μ ε E C R → Prop}
  {k : Cfg σ μ E C R}

/-- **Termination at an oracle is a run that halts with an end that is not bad.** -/
theorem poolTerminatesAt_iff_run :
    PoolTerminatesAt p po bad k ↔ ∃ l o, run p po k = .ret l o ∧ ¬ bad o :=
  ⟨fun ⟨l, o, hh, hb⟩ => ⟨l, o, iter_of_halts_toTStep hh, hb⟩,
    fun ⟨l, o, hr, hb⟩ => ⟨l, o, halts_toTStep_of_iter hr, hb⟩⟩

/-- Termination with more ends counted bad gives termination with fewer. -/
theorem PoolTerminatesAt.mono {bad' : Out σ μ ε E C R → Prop} (hb : ∀ o, bad' o → bad o)
    (h : PoolTerminatesAt p po bad k) : PoolTerminatesAt p po bad' k :=
  TStep.Terminates.mono hb h

/-- Termination with more ends counted bad gives termination with fewer. -/
theorem PoolTerminates.mono {bad' : Out σ μ ε E C R → Prop} (hb : ∀ o, bad' o → bad o)
    (h : PoolTerminates p bad k) : PoolTerminates p bad' k :=
  fun po => (h po).mono hb

/-! ## One oracle: proving and refuting -/

/-- **A run that halts with an end that is not bad proves termination at its oracle.** -/
theorem poolTerminatesAt_of_run {l : List (Ev E M)} {o : Out σ μ ε E C R}
    (h : run p po k = .ret l o) (hb : ¬ bad o) : PoolTerminatesAt p po bad k :=
  poolTerminatesAt_iff_run.mpr ⟨l, o, h, hb⟩

/-- **A run that halts with a bad end refutes termination at its oracle.** -/
theorem not_poolTerminatesAt_of_run {l : List (Ev E M)} {o : Out σ μ ε E C R}
    (h : run p po k = .ret l o) (hb : bad o) : ¬ PoolTerminatesAt p po bad k := by
  rw [poolTerminatesAt_iff_run]
  rintro ⟨l', o', h', hb'⟩
  rw [h] at h'
  cases h'
  exact hb' hb

/-- **An infinite run refutes termination at its oracle.** -/
theorem not_poolTerminatesAt_of_isRun {r : Nat → Cfg σ μ E C R} {ls : Nat → List (Ev E M)}
    (h : IsRun p po r ls) : ¬ PoolTerminatesAt p po bad (r 0) := by
  rw [poolTerminatesAt_iff_run]
  rintro ⟨l, o, hr, -⟩
  obtain ⟨s, hs⟩ := h.run_div
  rw [hr] at hs
  cases hs

/-- **An infinite run at one oracle refutes termination.** -/
theorem not_poolTerminates_of_isRun {r : Nat → Cfg σ μ E C R} {ls : Nat → List (Ev E M)}
    (h : IsRun p po r ls) : ¬ PoolTerminates p bad (r 0) :=
  fun ht => not_poolTerminatesAt_of_isRun h (ht po)

/-- **A first pool step that diverges refutes termination at its oracle**: a thread step that never
returns inside the pool step makes the run diverge with it. -/
theorem not_poolTerminatesAt_of_div {s : Str (Ev E M)} (h : poolStep p po (0, k) = .div s) :
    ¬ PoolTerminatesAt p po bad k := by
  rw [poolTerminatesAt_iff_run]
  rintro ⟨l, o, hr, -⟩
  unfold run at hr
  rw [run_unfold, h] at hr
  cases hr

/-- **An executable run that finishes with an end that is not bad proves termination at its
oracle.** -/
theorem poolTerminatesAt_of_runExec {fuel : Nat} {out : Array (Ev E M)} {o : Out σ μ ε E C R}
    (h : runExec p po fuel k = .done out o) (hb : ¬ bad o) : PoolTerminatesAt p po bad k :=
  poolTerminatesAt_of_run (runExec_done p po fuel k h) hb

/-- **An executable run that finishes with a bad end refutes termination.** -/
theorem not_poolTerminates_of_runExec {fuel : Nat} {out : Array (Ev E M)} {o : Out σ μ ε E C R}
    (h : runExec p po fuel k = .done out o) (hb : bad o) : ¬ PoolTerminates p bad k :=
  fun ht => not_poolTerminatesAt_of_run (runExec_done p po fuel k h) hb (ht po)

/-- **The end of the executable run within `fuel` pool steps**, if it finishes within them. -/
def runEnd? (p : Prog σ μ ε E C R M) (po : POrc) (fuel : Nat) (k : Cfg σ μ E C R) :
    Option (Out σ μ ε E C R) :=
  match runExec p po fuel k with
  | .done _ o => some o
  | _ => none

theorem runExec_of_runEnd? {fuel : Nat} {o : Out σ μ ε E C R} (h : runEnd? p po fuel k = some o) :
    ∃ out, runExec p po fuel k = .done out o := by
  unfold runEnd? at h
  split at h
  · cases h; exact ⟨_, ‹_›⟩
  · cases h

/-- **An executable run that ends within its fuel, not badly, proves termination at its
oracle.** -/
theorem poolTerminatesAt_of_runEnd? {fuel : Nat} {o : Out σ μ ε E C R}
    (h : runEnd? p po fuel k = some o) (hb : ¬ bad o) : PoolTerminatesAt p po bad k :=
  (runExec_of_runEnd? h).elim fun _ he => poolTerminatesAt_of_runExec he hb

/-- **An executable run that ends within its fuel, badly, refutes termination.** -/
theorem not_poolTerminates_of_runEnd? {fuel : Nat} {o : Out σ μ ε E C R}
    (h : runEnd? p po fuel k = some o) (hb : bad o) : ¬ PoolTerminates p bad k :=
  (runExec_of_runEnd? h).elim fun _ he => not_poolTerminates_of_runExec he hb

/-! ## Every interleaving ends -/

/-- **Every interleaving from `k` ends**, at the threads' oracles of `po`: when no thread can move,
the stop is not bad; and every thread that can move moves without diverging, into a fault that
is not bad or a configuration from which every interleaving ends. It reads no scheduler's
answer (`AllEnd.sched`). -/
inductive AllEnd (p : Prog σ μ ε E C R M) (po : POrc) (bad : Out σ μ ε E C R → Prop) :
    Cfg σ μ E C R → Prop where
  /-- the stop, the moves that end without a fault, the faults and the divergences from `k` -/
  | intro {k : Cfg σ μ E C R}
      (stop : k.readyList = [] → ¬ bad (.ok (), k))
      (next : ∀ i ∈ k.readyList, ∀ l k', move p po k i = some (.ret l (.ok (), k')) →
        AllEnd p po bad k')
      (fault : ∀ i ∈ k.readyList, ∀ l f k', move p po k i = some (.ret l (.error f, k')) →
        ¬ bad (.error (i, f), k'))
      (noDiv : ∀ i ∈ k.readyList, ∀ s, move p po k i ≠ some (.div s)) :
      AllEnd p po bad k

/-- **Every interleaving ends from `k` at the threads' oracles of `po`, whatever the scheduler**:
`AllEnd` reads `po`'s thread oracles only. -/
theorem AllEnd.sched (s : Nat → Nat) (h : AllEnd p po bad k) : AllEnd p ⟨po.thr, s⟩ bad k := by
  induction h with
  | intro stop _ fault noDiv ih => exact .intro stop ih fault noDiv

/-- **Every interleaving ends, so the run terminates** from every step index. -/
theorem AllEnd.terminates (h : AllEnd p po bad k) :
    ∀ n, (toTStep (poolStep p po)).Terminates bad (n, k) := by
  induction h with
  | @intro k stop next fault noDiv ih =>
    intro n
    cases hp : k.pick (po.sched n) with
    | none =>
      refine TStep.terminates_of_ret (es := []) (r := (.ok (), k))
        (by simp [toTStep, poolStep, hp]) ?_
      exact stop (pick_eq_none.mp hp)
    | some i =>
      have hi : i ∈ k.readyList := List.mem_of_getElem? hp
      cases hm : move p po k i with
      | none =>
        have := move_isSome p po k i
        rw [hm, pick_ready hp] at this
        cases this
      | some x =>
        cases x with
        | div s => exact absurd hm (noDiv i hi s)
        | ret l y =>
          obtain ⟨res, k'⟩ := y
          cases res with
          | error f =>
            refine TStep.terminates_of_ret (es := l) ?_ (fault i hi l f k' hm)
            simp [toTStep, poolStep, hp, hm, onMove, T.map_ret]
          | ok u =>
            cases u
            by_cases he : k'.readyList.isEmpty
            · refine TStep.terminates_of_ret (es := l) (r := (.ok (), k'))
                (by simp [toTStep, poolStep, hp, hm, onMove, he, T.map_ret]) ?_
              cases next i hi l k' hm with
              | intro stop' _ _ _ => exact stop' (List.isEmpty_iff.mp he)
            · exact TStep.Terminates.step (es := l)
                (by simp [toTStep, poolStep, hp, hm, onMove, he, T.map_ret])
                (ih i hi l k' hm (n + 1))

/-- **Every interleaving ends, so the run terminates at `po`.** -/
theorem AllEnd.terminatesAt (h : AllEnd p po bad k) : PoolTerminatesAt p po bad k :=
  h.terminates 0

/-- **Every interleaving ends at every pool oracle: termination at every oracle.** -/
theorem poolTerminates_of_allEnd (h : ∀ po, AllEnd p po bad k) : PoolTerminates p bad k :=
  fun po => (h po).terminatesAt

/-! ### The measure rule -/

/-- **The measure rule for pool runs**: an invariant `Inv` kept by every move of a thread that
can move and ends without a fault, on which a measure `ν` into a type with a well-founded relation
`rel` decreases; no move from `Inv` diverges or ends in a bad fault, and no stop at `Inv` is bad.
Every interleaving then ends from every configuration of `Inv`. The measure reads the whole
configuration: the threads, the memory and the barriers. -/
theorem allEnd_of_measure {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (Inv : Cfg σ μ E C R → Prop) (ν : Cfg σ μ E C R → W)
    (hstop : ∀ k, Inv k → k.readyList = [] → ¬ bad (.ok (), k))
    (hnext : ∀ k i l k', Inv k → i ∈ k.readyList → move p po k i = some (.ret l (.ok (), k')) →
      Inv k' ∧ rel (ν k') (ν k))
    (hfault : ∀ k i l f k', Inv k → i ∈ k.readyList →
      move p po k i = some (.ret l (.error f, k')) → ¬ bad (.error (i, f), k'))
    (hdiv : ∀ k i s, Inv k → i ∈ k.readyList → move p po k i ≠ some (.div s)) :
    ∀ k, Inv k → AllEnd p po bad k := by
  suffices key : ∀ w k, ν k = w → Inv k → AllEnd p po bad k from fun k => key _ k rfl
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    intro k hw hk
    refine .intro (hstop k hk) (fun i hi l k' hm => ?_) (fun i hi l f k' hm =>
      hfault k i l f k' hk hi hm) (fun i hi s => hdiv k i s hk hi)
    obtain ⟨hk', hlt⟩ := hnext k i l k' hk hi hm
    exact ih _ (hw ▸ hlt) k' rfl hk'

/-- **The measure rule for pool runs, with a `Nat` measure.** -/
theorem allEnd_of_measure_nat (Inv : Cfg σ μ E C R → Prop) (ν : Cfg σ μ E C R → Nat)
    (hstop : ∀ k, Inv k → k.readyList = [] → ¬ bad (.ok (), k))
    (hnext : ∀ k i l k', Inv k → i ∈ k.readyList → move p po k i = some (.ret l (.ok (), k')) →
      Inv k' ∧ ν k' < ν k)
    (hfault : ∀ k i l f k', Inv k → i ∈ k.readyList →
      move p po k i = some (.ret l (.error f, k')) → ¬ bad (.error (i, f), k'))
    (hdiv : ∀ k i s, Inv k → i ∈ k.readyList → move p po k i ≠ some (.div s)) :
    ∀ k, Inv k → AllEnd p po bad k :=
  allEnd_of_measure Nat.lt_wfRel.wf Inv ν hstop hnext hfault hdiv

/-! ### The check over every interleaving -/

section Check

variable (p po bad) [DecidablePred bad]

/-- **The check over every interleaving**, to depth `fuel`: from `k`, the stop when no thread can
move, and every move of every thread that can move, followed through moves that end without a
fault. `true` exactly when no interleaving makes `fuel` moves that end without a fault, every stop
and fault is not bad, and no move diverges; a move that diverges, a bad end and the exhaustion of
`fuel` all give `false`. It explores the interleavings as a tree, with no memory of the
configurations it has seen. -/
def allEnd? : Nat → Cfg σ μ E C R → Bool
  | 0, _ => false
  | fuel + 1, k =>
    (!k.readyList.isEmpty || !decide (bad (.ok (), k))) &&
    k.readyList.all fun i =>
      match move p po k i with
      | some (.ret _ (.ok (), k')) => allEnd? fuel k'
      | some (.ret _ (.error f, k')) => !decide (bad (.error (i, f), k'))
      | _ => false

variable {p po bad}

/-- **The check is sound**: `true` proves that every interleaving ends. -/
theorem allEnd_of_check : ∀ {fuel : Nat} {k : Cfg σ μ E C R}, allEnd? p po bad fuel k = true →
    AllEnd p po bad k
  | 0, _, h => by cases h
  | fuel + 1, k, h => by
    simp only [allEnd?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    obtain ⟨hs, hall⟩ := h
    refine .intro (fun he => ?_) (fun i hi l k' hm => ?_) (fun i hi l f k' hm => ?_)
      (fun i hi s hm => ?_)
    · rw [he] at hs
      simpa using hs
    · have := hall i hi
      rw [hm] at this
      exact allEnd_of_check this
    · have := hall i hi
      rw [hm] at this
      simpa using this
    · have := hall i hi
      rw [hm] at this
      cases this

/-- **A check that passes at every pool oracle proves termination at every oracle.** When evaluation
never needs an oracle's answer, as when the threads' steps read no oracle, the check evaluates with
the pool oracle left a variable, so evaluation proves the hypothesis (`fun _ => ⟨fuel, rfl⟩`). When
a step branches on an answer, evaluation decides the check at fixed thread oracles only, at every
scheduler with them; termination at every oracle then needs the measure rule, or a proof of the
hypothesis by hand. -/
theorem poolTerminates_of_check (h : ∀ po, ∃ fuel, allEnd? p po bad fuel k = true) :
    PoolTerminates p bad k :=
  poolTerminates_of_allEnd fun po => (h po).elim fun _ hc => allEnd_of_check hc

end Check

/-! ## Fair termination -/

/-- **The run from `k` at `po` is fair, if infinite**: every infinite run of pool steps from `k` at
`po` is weakly fair under the criterion `Cr` (there is at most one, `IsRun.unique`). -/
def FairRuns (Cr : Criterion Tid) (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) :
    Prop :=
  ∀ r ls, r 0 = k → IsRun p po r ls → WeakFair Cr (IsRun.sched po r) (IsRun.en r)

/-- **Fair termination**: termination at every pool oracle whose run from `k`, if infinite, is
weakly fair under the criterion `Cr`. -/
def PoolTerminatesFair (Cr : Criterion Tid) (p : Prog σ μ ε E C R M)
    (bad : Out σ μ ε E C R → Prop) (k : Cfg σ μ E C R) : Prop :=
  ∀ po, FairRuns Cr p po k → PoolTerminatesAt p po bad k

/-- **Termination at every oracle gives fair termination**, under every criterion. -/
theorem PoolTerminates.fair (Cr : Criterion Tid) (h : PoolTerminates p bad k) :
    PoolTerminatesFair Cr p bad k :=
  fun po _ => h po

/-- **The infinite run from a configuration at an oracle is unique**: the pool step is a
function. -/
theorem IsRun.unique {r r' : Nat → Cfg σ μ E C R} {ls ls' : Nat → List (Ev E M)}
    (h : IsRun p po r ls) (h' : IsRun p po r' ls') (h0 : r' 0 = r 0) : ∀ n, r' n = r n ∧
      ls' n = ls n := by
  have hr : ∀ n, r' n = r n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e := h' n
      rw [ih, h n] at e
      simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
      exact e.2.2.symm
  intro n
  refine ⟨hr n, ?_⟩
  have e := h' n
  rw [hr n, h n] at e
  simp only [T.ret.injEq] at e
  exact e.1.symm

/-- **A weakly fair infinite run refutes fair termination.** -/
theorem not_poolTerminatesFair_of_isRun {Cr : Criterion Tid} {r : Nat → Cfg σ μ E C R}
    {ls : Nat → List (Ev E M)} (h : IsRun p po r ls)
    (hf : WeakFair Cr (IsRun.sched po r) (IsRun.en r)) : ¬ PoolTerminatesFair Cr p bad (r 0) := by
  intro ht
  refine not_poolTerminatesAt_of_isRun h (ht po fun r' ls' h0 h' => ?_)
  have e : r' = r := funext fun n => (h.unique h' h0 n).1
  subst e
  exact hf

end FVM.Concurrency
