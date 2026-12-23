import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Fair`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolfair"
%%%

Fairness, and stalled threads ({ref "pool-layer-fairness"}[Fairness]).

- Fairness: {name}`FVM.Concurrency.Criterion`, {name}`FVM.Concurrency.WeakFair`,
  {name}`FVM.Concurrency.StrongFair`, {name}`FVM.Concurrency.Criterion.all`,
  {name}`FVM.Concurrency.Criterion.none`, {name}`FVM.Concurrency.Criterion.started`,
  {name}`FVM.Concurrency.Criterion.hsa`, {name}`FVM.Concurrency.Criterion.lobe`;
  {name}`FVM.Concurrency.StrongFair.toWeak`, {name}`FVM.Concurrency.WeakFair.mono`,
  {name}`FVM.Concurrency.StrongFair.mono`, {name}`FVM.Concurrency.weakFair_none`,
  {name}`FVM.Concurrency.started_imp_lobe`, {name}`FVM.Concurrency.live_transfer`,
  {name}`FVM.Concurrency.WeakFair.disabled`, {name}`FVM.Concurrency.StrongFair.disabled`.
- Machine closure: {name}`FVM.Concurrency.MachineClosed`, {name}`FVM.Concurrency.PrefixDetermined`,
  {name}`FVM.Concurrency.safety_indep`.
- Infinite runs: {name}`FVM.Concurrency.IsRun`, {name}`FVM.Concurrency.IsRun.sched`,
  {name}`FVM.Concurrency.IsRun.en`; {name}`FVM.Concurrency.IsRun.reach`,
  {name}`FVM.Concurrency.IsRun.run_div`, {name}`FVM.Concurrency.IsRun.run_div_events`.
- Stalled threads: {name}`FVM.Concurrency.stepEmits`, {name}`FVM.Concurrency.ThreadStalled`,
  {name}`FVM.Concurrency.PoolStalled`; {name}`FVM.Concurrency.exists_threadStalled`,
  {name}`FVM.Concurrency.IsRun.exists_threadStalled`,
  {name}`FVM.Concurrency.IsRun.exists_threadStalled_emits`.

Both kinds of fairness are stated with the trace layer's {name}`FVM.InfOften` and
{name}`FVM.EvAlways`, for a schedule `sch : Nat → Option τ`, the thread that step `m` runs, and
`en m`, the threads enabled at step `m`. The criteria are {name FVM.Concurrency.Criterion.all}`all`,
every thread; {name FVM.Concurrency.Criterion.none}`none`, no thread, so that every schedule is fair
({name}`FVM.Concurrency.weakFair_none`); {name FVM.Concurrency.Criterion.started}`started`, the
threads scheduled at least once; {name FVM.Concurrency.Criterion.hsa}`hsa`, the threads with no
enabled thread of a smaller id; and {name FVM.Concurrency.Criterion.lobe}`lobe`, the threads such
that some thread with an id at least as large has run a step. The last two keep the names of their
source ({ref "credits-the-pool-layer"}[Credits]), which the Glossary expands.

A schedule fair under a criterion is fair under every criterion that selects fewer threads, so a
property of the schedules fair under one criterion holds of those fair under a criterion that
selects more ({name}`FVM.Concurrency.live_transfer`). Strong fairness implies weak fairness. Under
either, with the criterion that selects every thread, a thread scheduled finitely often is not
starved but blocked: under weak fairness it is disabled infinitely often, under strong fairness from
some step on. A thread waiting for a lock that others keep taking and releasing is enabled and
disabled infinitely often: selecting every thread, strong fairness schedules it infinitely often
and weak fairness need not; neither gives it the lock, which another may take between its wake-up
and its retry.

An infinite run of the pool ({name}`FVM.Concurrency.IsRun`) is a sequence of pool configurations
`r n` such that pool step `n` from `r n` goes on to `r (n + 1)`. Its schedule is the scheduler's
pick, and its enabled threads those that can move; it is the pool's run, which diverges
({name}`FVM.Concurrency.IsRun.run_div`). Stalled threads ({name}`FVM.Concurrency.ThreadStalled`) and
pools ({name}`FVM.Concurrency.PoolStalled`) count pool steps: a thread that loops inside one atomic
step makes the pool's run diverge with no further pool step, which is no
{name FVM.Concurrency.IsRun}`IsRun`. A stalled thread is not a silenced one, which takes no move
after its undefined behaviour. Under the default progress predicate
({name}`FVM.Concurrency.stepEmits`), the bound on the threads holds by itself, since a spawn emits
its event ({name}`FVM.Concurrency.IsRun.exists_threadStalled_emits`).

Tests: `FVM.Tests.Concurrency.Pool.Fair` runs a spin-wait on the toy pool: the main thread sets
a flag, and its child spins until it sees it. Under the schedule that always picks the second thread
that can move, the child spins with no event and the pool never stops; under round robin it stops.
The first schedule is an infinite run on which the child is stalled while the main thread starves, a
schedule that is not weakly fair. Fairness of concrete schedules: one that always runs one thread is
fair under the criterion that selects none, and round robin is strongly fair under the criterion
that selects every thread.

{docstring FVM.Concurrency.Criterion}

{docstring FVM.Concurrency.WeakFair}

{docstring FVM.Concurrency.StrongFair}

{docstring FVM.Concurrency.Criterion.started}

{docstring FVM.Concurrency.safety_indep}

{docstring FVM.Concurrency.IsRun}

{docstring FVM.Concurrency.ThreadStalled}

{docstring FVM.Concurrency.IsRun.exists_threadStalled_emits}
