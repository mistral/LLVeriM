import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.InPlace`" =>
%%%
tag := "memory-layer-fvmmemoryinplace"
%%%

A request updated in place by compiled code, with proofs kept on the request
({ref "building-a-language-running-fast"}[Running fast], in Building a language on FVM).

- The memory taken out of the state: {name}`FVM.Memory.Lens.take`.
- A request split into a check and a write: {name}`FVM.Memory.Splits`,
  {name}`FVM.Memory.Splits.of_ok`.
- The request as its check, then its write in place: {name}`FVM.Memory.memOpInPlace`,
  {name}`FVM.Memory.run_memOpInPlace`; the equation to the request through the lens,
  {name}`FVM.Memory.memOp_eq_inPlace`.
- A threaded access in place: {name}`FVM.Memory.memOpTInPlace`; the equation to the threaded
  access, {name}`FVM.Memory.memOpT_eq_inPlace`.

In more detail:

- The hole that {name FVM.Memory.memOpInPlace}`memOpInPlace` leaves through
  {name FVM.Memory.Lens.take}`Lens.take` is the model's initial memory,
  {name FVM.Memory.MemModel.init}`MemModel.init`, which no run sees: the new memory replaces it
  before the request returns.
- {name FVM.Memory.memOp_eq_inPlace}`memOp_eq_inPlace` holds for every lens and every request that
  splits, and asks no law of the memory model: on a failed check both sides end with the error and
  the state as it was, and on success both end with the write's answer and its new memory in the
  state, by the lens law that the last write wins.
- A language's semantics does not call {name FVM.Memory.memOpInPlace}`memOpInPlace`; only the
  form in place of its access function does, which a `@[csimp]` lemma of the language's installs,
  proved one request at a time from {name FVM.Memory.memOp_eq_inPlace}`memOp_eq_inPlace`; proofs
  and the kernel keep {name FVM.Memory.memOp}`memOp`.
- A threaded access ({name}`FVM.Memory.memOpT`) runs {name FVM.Memory.memOp}`memOp` inside FVM's
  compiled code, so the `@[csimp]` lemma of a language's access function does not reach it. Its
  form in place, {name FVM.Memory.memOpTInPlace}`memOpTInPlace`, reads the thread's state, runs the
  check and the write that the state selects through
  {name FVM.Memory.memOpInPlace}`memOpInPlace`, and writes the new thread state back;
  {name FVM.Memory.memOpT_eq_inPlace}`memOpT_eq_inPlace` equates the two when the request splits
  at every thread state. A language that makes threaded accesses sends them through a function of
  its own too, with a `@[csimp]` lemma of its own proved from that equation.

Tests: `FVM.Tests.Core.Memory.InPlace`, on an array memory of its own, whose cells are one array,
beside a counter in the language state: its store and its allocation split; its access function's
form in place is installed by a `@[csimp]` lemma proved from the splits; compiled, the access
function answers each request as the handler run directly, on success and on failure, where the
state is the one before the request; and a run of 1000 allocations then 1000 stores, as Lean's
interpreter runs it, updates the array in place at every request through the access function and
copies it at every request through {name FVM.Memory.memOp}`memOp`. With the counter as the running
thread's state, a threaded store splits at every count, the language's threaded store is installed
in its form in place by a `@[csimp]` lemma proved from
{name FVM.Memory.memOpT_eq_inPlace}`memOpT_eq_inPlace`, and 1000 threaded stores update the array
in place through it and copy it at every store through {name FVM.Memory.memOpT}`memOpT`.

{docstring FVM.Memory.Lens.take}

{docstring FVM.Memory.Splits}

{docstring FVM.Memory.memOpInPlace}

{docstring FVM.Memory.memOp_eq_inPlace}

{docstring FVM.Memory.memOpTInPlace}

{docstring FVM.Memory.memOpT_eq_inPlace}
