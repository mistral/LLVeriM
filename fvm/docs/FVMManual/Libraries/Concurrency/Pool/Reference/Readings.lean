import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Readings`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolreadings"
%%%

The readings of what a faulting move keeps, and the exact verdict over them
({ref "pool-layer-readings-and-the-exact-verdict"}[Readings and the exact verdict]).

- Readings: {name}`FVM.Concurrency.Reading`, {name}`FVM.Concurrency.Reading.whole`,
  {name}`FVM.Concurrency.Reading.unexec`, {name}`FVM.Concurrency.Reading.all`,
  {name}`FVM.Concurrency.Reading.keepOf`, {name}`FVM.Concurrency.Reading.dropOf`,
  {name}`FVM.Concurrency.Judge.reading`; {name}`FVM.Concurrency.Judge.reading.toUbAlways`,
  {name}`FVM.Concurrency.ReportsJ.ubAlways_of_reading`,
  {name}`FVM.Concurrency.RunJ.ubAlways_of_reading`,
  {name}`FVM.Concurrency.not_reportsJ_reading_of_not_ubAlways`,
  {name}`FVM.Concurrency.reportsJ_reading_whole_iff`,
  {name}`FVM.Concurrency.reportsJ_reading_unexec_iff`.
- The exact verdict: {name}`FVM.Concurrency.ReportsEvery`, {name}`FVM.Concurrency.ReadingsDiffer`;
  {name}`FVM.Concurrency.noneReports_iff`, {name}`FVM.Concurrency.reportsEvery_or_differ_or_none`,
  {name}`FVM.Concurrency.ReportsEvery.not_differ`, {name}`FVM.Concurrency.ReportsEvery.letterFirst`,
  {name}`FVM.Concurrency.ReportsEvery.unexec`, {name}`FVM.Concurrency.ReportsEvery.toUbAlways`,
  {name}`FVM.Concurrency.ReadingsDiffer.toUbAlways`,
  {name}`FVM.Concurrency.not_reportsEvery_of_not_ubAlways`.
- When the readings agree: {name}`FVM.Concurrency.FaultsFixed`;
  {name}`FVM.Concurrency.Judge.reading_iff_of_fixed`,
  {name}`FVM.Concurrency.reportsJ_reading_iff_of_fixed`,
  {name}`FVM.Concurrency.reportsJ_ubAlways_iff_of_fixed`,
  {name}`FVM.Concurrency.RunJ.reading_of_fixed`, {name}`FVM.Concurrency.reportsEvery_of_fixed`,
  {name}`FVM.Concurrency.not_reportsJ_ubAlways_iff_of_fixed`.
- One run every reading reports: {name}`FVM.Concurrency.Judge.fixed`;
  {name}`FVM.Concurrency.Reach.toJ`, {name}`FVM.Concurrency.Judge.fixed.toReading`,
  {name}`FVM.Concurrency.reportsEvery_of_fixedJ`, {name}`FVM.Concurrency.reportsEvery_of_reach`,
  {name}`FVM.Concurrency.poolStep_moveFault`, {name}`FVM.Concurrency.reportsEvery_of_runN_step`.

In more detail:

- A reading has two fields: {name FVM.Concurrency.Reading.wr}`wr`, whether a faulting move's writes
  stay, and {name FVM.Concurrency.Reading.acc}`acc`, whether the accesses of a move that is
  undefined behaviour under every oracle of its thread stay. The filters it applies are
  {name FVM.Concurrency.Reading.keepOf}`keepOf`, which keeps every event when the writes stay and is
  `keep` otherwise, and {name FVM.Concurrency.Reading.dropOf}`dropOf`, which is
  {name FVM.Concurrency.Reading.keepOf}`keepOf` when the accesses stay and `drop` otherwise.
  {name FVM.Concurrency.Judge.reading}`Judge.reading` is
  {name FVM.Concurrency.Judge.unexec}`Judge.unexec` with these two filters, so a fault of another
  error kind than {name FVM.Memory.ErrKind.ub}`ub` keeps its events whole under every reading.
- The language's two filters say what "writes" and "accesses" are: `keep` should remove a faulting
  operation's writes, and `drop` may remove all its accesses, as for
  {name FVM.Concurrency.Judge.unexec}`Judge.unexec`. So the judge of the reading that keeps the
  writes and drops the accesses filters a move that is undefined behaviour under every oracle by
  `drop`, writes included, and leaves every other faulting move whole.
- {name FVM.Concurrency.ReportsEvery}`ReportsEvery` lets each reading report at oracles of its own:
  the readings answer what the definition leaves open, not which values the threads' choices take.
- {name FVM.Concurrency.FaultsFixed}`FaultsFixed` is a condition on every move of the program that
  faults, from any configuration, at one pool oracle; the theorems on the exact verdict ask it at
  every oracle. A single run asks less:
  {name FVM.Concurrency.reportsEvery_of_reach}`reportsEvery_of_reach` asks only that the run's last
  move, its only fault, log no event that either filter removes.
- {name FVM.Concurrency.Reach.toJ}`Reach.toJ` reads a run of the pool as a run with silenced threads
  under any judge, none silenced; {name FVM.Concurrency.poolStep_moveFault}`poolStep_moveFault`
  reads the faulting move off a step of the pool's run that ends in a fault.

Tests: `FVM.Tests.Concurrency.Pool.Readings` runs the program of one thread of
`FVM.Tests.Concurrency.Pool.LetterFirst` whose step writes the memory and then has undefined
behaviour whatever its oracle, its events filtered by a filter that removes memory events, as both
`keep` and `drop`. Under a model that rejects every run log with a memory event, letter-first's
reading reports nothing, while the reading that drops the writes and keeps the accesses, and
{name FVM.Concurrency.Judge.unexec}`Judge.unexec`, report its undefined behaviour, so the readings
differ, and the judge {name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways` reports it; under a
model that accepts only run logs with a memory event, it is the other way round. Every reading
reports the undefined behaviour of a program whose step has it and logs nothing, at one run.

{docstring FVM.Concurrency.Reading}

{docstring FVM.Concurrency.Judge.reading}

{docstring FVM.Concurrency.ReportsEvery}

{docstring FVM.Concurrency.ReadingsDiffer}

{docstring FVM.Concurrency.not_reportsEvery_of_not_ubAlways}

{docstring FVM.Concurrency.reportsEvery_of_fixed}
