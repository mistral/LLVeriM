import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Machine`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolmachine"
%%%

A frame semantics as a pool program ({ref "pool-layer-a-frame-semantics-as-a-pool-program"}[A
frame semantics as a pool program]).

- Thread semantics: {name}`FVM.Concurrency.ThreadSem`, {name}`FVM.Concurrency.ThreadSem.ofFrame`,
  {name}`FVM.Concurrency.ThreadSem.machK`, {name}`FVM.Concurrency.ThreadSem.machNext`,
  {name}`FVM.Concurrency.ThreadSem.step`, {name}`FVM.Concurrency.ThreadSem.prog`.
- The step at a machine state: {name}`FVM.Concurrency.ThreadSem.step_mach`,
  {name}`FVM.Concurrency.ThreadSem.step_other`, {name}`FVM.Concurrency.ThreadSem.machNext_req`,
  {name}`FVM.Concurrency.ThreadSem.machNext_none`, {name}`FVM.Concurrency.ThreadSem.step_mach_none`.
- Plain thread semantics: {name}`FVM.Concurrency.ThreadSem.Plain`,
  {name}`FVM.Concurrency.ThreadSem.ofFrame_plain`, {name}`FVM.Concurrency.ThreadSem.NoReq`;
  {name}`FVM.Concurrency.ThreadSem.step_mach_plain`,
  {name}`FVM.Concurrency.ThreadSem.run_step_mach_plain`,
  {name}`FVM.Concurrency.ThreadSem.events_step_mach_plain`.
- A pool of one thread: {name}`FVM.Concurrency.run_embed`,
  {name}`FVM.Concurrency.ThreadSem.run_machine`, {name}`FVM.Concurrency.ThreadSem.run_call`.

A thread's control is a machine state ({name FVM.Concurrency.ThreadSem.mach}`mach`) or one of the
language's own ({name FVM.Concurrency.ThreadSem.other}`other` steps from it);
{name FVM.Concurrency.ThreadSem.view}`view` reads a control back as the machine state at which the
step runs the machine. The step at a request ({name FVM.Concurrency.ThreadSem.call}`call`) and the
step at the machine's end ({name FVM.Concurrency.ThreadSem.fin}`fin`) end as the language says;
{name FVM.Concurrency.ThreadSem.enter}`enter` runs as each step begins and
{name FVM.Concurrency.ThreadSem.around}`around` wraps each machine step, both doing nothing by
default. With them, a step at a machine state that makes no request is the machine step inside the
bookkeeping, its end read as the pool's ({name}`FVM.Concurrency.ThreadSem.step_mach_none`). In a
plain thread semantics, it is the machine step with its value read as the pool's, so its run has
the machine step's events, state and error ({name}`FVM.Concurrency.ThreadSem.run_step_mach_plain`),
whether it ends, fails or diverges ({name}`FVM.Concurrency.ThreadSem.events_step_mach_plain`).

{name}`FVM.Concurrency.run_embed` generalises {name}`FVM.Concurrency.run_single` to a pool program
whose step at the start's thread, at controls `j c` that embed the states `c` of a sequential loop,
is the loop's step with its controls mapped by `j`, and that adds no memory event: its pool of one
thread runs as the loop. {name}`FVM.Concurrency.ThreadSem.run_machine` is its case for the machine,
`j` being {name FVM.Concurrency.ThreadSem.mach}`mach`, and holds for every error classifier.

Tests: `FVM.Tests.Concurrency.Pool.Machine` gives a toy language by its frame semantics, whose
functions count down or call others in sequence, and whose calls of `spawn` and `join` the
interception hands to the pool, made a pool program by
{name FVM.Concurrency.ThreadSem.ofFrame}`ThreadSem.ofFrame`. A main thread that spawns a countdown,
counts down itself and joins the child runs in the pool with each thread's events and result; a
program that intercepts nothing runs as its machine
({name FVM.Concurrency.ThreadSem.run_machine}`run_machine`,
{name FVM.Concurrency.ThreadSem.run_call}`run_call` on the instance, and the computed runs
compared), and a step that makes no request has the machine step's events.

{docstring FVM.Concurrency.ThreadSem}

{docstring FVM.Concurrency.ThreadSem.ofFrame}

{docstring FVM.Concurrency.ThreadSem.step}

{docstring FVM.Concurrency.ThreadSem.step_mach_plain}

{docstring FVM.Concurrency.run_embed}

{docstring FVM.Concurrency.ThreadSem.run_machine}

{docstring FVM.Concurrency.ThreadSem.run_call}
