import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Single`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolsingle"
%%%

A pool of one thread ({ref "pool-layer-a-pool-of-one-thread"}[A pool of one thread]).

- {name}`FVM.Concurrency.Next.ofSum`, {name}`FVM.Concurrency.Prog.ofSeq`,
  {name}`FVM.Concurrency.tag0`, {name}`FVM.Concurrency.Out.single`, {name}`FVM.Concurrency.oneCfg`;
  {name}`FVM.Concurrency.poolStep_one`, {name}`FVM.Concurrency.run_single`.

{name}`FVM.Concurrency.Out.single` reads the end of the pool as the thread's. The theorem holds for
every error classifier given to {name FVM.Concurrency.Prog.ofSeq}`Prog.ofSeq`, and with the default
hook the pool adds no memory event. The proof is a lockstep simulation ({name}`FVM.iter_sim`): the
scheduler picks among the threads that can move, so the one thread moves at every pool step, and the
pool stops in the step that finishes it. The map that tags the events is a morphism of the trace
base that commutes with the loop ({name}`FVM.T.mapEv_iterMorph`;
{ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop]).

Tests: `FVM.Tests.Concurrency.Pool.Single` runs sequential loops over the toy memory on their
own and as a pool of one thread, with three ends: a result, an error, and a divergence, whose pool
is an infinite run ({name FVM.Concurrency.IsRun}`IsRun`). The erring loop runs as its thread with
its error of error kind {name FVM.Memory.ErrKind.ub}`ub`, by default, and of error kind
{name FVM.Memory.ErrKind.trap}`trap`.

{docstring FVM.Concurrency.Prog.ofSeq}

{docstring FVM.Concurrency.run_single}
