import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Reach`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolreach"
%%%

Reachability and the pool step ({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]).

- Reachability: {name}`FVM.Concurrency.MoveOk`, {name}`FVM.Concurrency.MoveFault`,
  {name}`FVM.Concurrency.Reach`, {name}`FVM.Concurrency.StepCase`;
  {name}`FVM.Concurrency.MoveOk.cases`, {name}`FVM.Concurrency.MoveFault.err`,
  {name}`FVM.Concurrency.MoveFault.join`, {name}`FVM.Concurrency.MoveFault.join_why`,
  {name}`FVM.Concurrency.MoveFault.bar`,
  {name}`FVM.Concurrency.Reach.trans`; {name}`FVM.Concurrency.Cfg.stuck_iff`,
  {name}`FVM.Concurrency.Cfg.barMove_err`, {name}`FVM.Concurrency.Cfg.barMove_ok`.
- The pool step: {name}`FVM.Concurrency.Out`, {name}`FVM.Concurrency.onMove`,
  {name}`FVM.Concurrency.poolStep`, {name}`FVM.Concurrency.runN`,
  {name}`FVM.Concurrency.StepResultSound`; {name}`FVM.Concurrency.runN_zero`,
  {name}`FVM.Concurrency.runN_succ`, {name}`FVM.Concurrency.poolStep_sound`,
  {name}`FVM.Concurrency.runN_sound`.

The bounded run {name FVM.Concurrency.runN}`runN` `p po n` is at most `n` pool steps: an
abbreviation of the iteration layer's {name}`FVM.iterN` of the pool step
({ref "iteration-layer-fvmiterationfuel"}[`FVM.Core.Iteration.Fuel`]), whose laws it inherits.

A move without a fault is one of four ({name}`FVM.Concurrency.StepCase`,
{name}`FVM.Concurrency.MoveOk.cases`): a running thread's step, a join of a finished thread not
joined before, a wake-up on a predicate that holds, or the answer to a barrier request or wait.

A barrier move without a fault emits one barrier event of the moving thread, keeps the memory, and
changes no thread but the moving thread's status and, for a creation, its count of creations
({name}`FVM.Concurrency.Cfg.barMove_ok`). A barrier fault leaves the pool configuration as it was
({name}`FVM.Concurrency.Cfg.barMove_err`). An arrival at a barrier that does not exist, or a drop
from one, is a fault; a wait for a phase of one never moves. A barrier request or wait is answered
exactly when it can move ({name}`FVM.Concurrency.Cfg.barMove_isSome`, in `Pool.Basic`).

Tests: none of its own; `FVM.Tests.Concurrency.Pool.Basic` runs the toy pool under every
schedule of a bounded length and every interleaving.

{docstring FVM.Concurrency.Reach}

{docstring FVM.Concurrency.StepCase}

{docstring FVM.Concurrency.poolStep}

{docstring FVM.Concurrency.runN_sound}
