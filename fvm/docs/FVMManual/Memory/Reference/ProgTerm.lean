import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.ProgTerm`" =>
%%%
tag := "memory-layer-fvmmemoryprogterm"
%%%

The error assertion by error kind for termination
({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]). It imports
`FVM.Core.Memory.ProgTotal`.

- The error assertion: {name}`FVM.Memory.termQE`; {name}`FVM.Memory.termQE_allowedTerm`,
  {name}`FVM.Memory.termQE_trap`, {name}`FVM.Memory.termQE_kindQE`,
  {name}`FVM.Memory.LTriple.kindQE_of_termQE`.
- The request rule: {name}`FVM.Memory.memOp_termQE`, {name}`FVM.Memory.LTriple.memOpTerm`; a
  stronger guard that rules failures out, {name}`FVM.Memory.LocalG.narrow`.
- No bad end: {name}`FVM.Memory.no_badTerm`, at the memory's error kind
  {name}`FVM.Memory.no_badTerm_mem`.
- Termination: {name}`FVM.Memory.LTriple.terminatesTerm`
  ({ref "effects-layer-proving-termination"}[Proving termination]).

In more detail:

- {name FVM.Memory.termQE}`termQE` is {name FVM.Memory.kindQE}`kindQE` with
  {name FVM.Memory.ErrKind.exhausted}`exhausted` false too, so it entails it, and a triple under it
  is one under {name FVM.Memory.kindQE}`kindQE`.
- {name FVM.Memory.memOp_termQE}`memOp_termQE` has the hypotheses of
  {name FVM.Memory.memOp_kindQE}`memOp_kindQE`, with `hterm` (every failure that the request admits
  is a trap) in place of `hub` (every such failure has an allowed error kind).
- A request that may exhaust a resource admits that failure, so the rule asks a specification
  under a guard on the global part that leaves room:
  {name FVM.Memory.LocalG.narrow}`LocalG.narrow` derives it from the request's specification and
  the fact that under the stronger guard every failure of the request is one that a second
  predicate admits.
- {name FVM.Memory.LTriple.terminatesTerm}`LTriple.terminatesTerm` is
  {name FVM.Memory.LTriple.terminates}`LTriple.terminates` with the condition on the error
  assertion discharged: its `bad` may pick any outcome whose error kind is not
  {name FVM.Memory.ErrKind.trap}`trap`.

Tests: `FVM.Tests.Core.Memory.ProgTerm` proves, on the toy language of
`FVM.Tests.Core.Memory.ProgUnknown`, that an exhausted memory and undefined behaviour meet no
{name FVM.Memory.termQE}`termQE` and an exit meets it as the trap assertion; the request rule on a
request that may fail with each error kind but {name FVM.Memory.ErrKind.unsupported}`unsupported`: a
checked load past the end of a block, which traps, under {name FVM.Memory.termQE}`termQE`; an
allocation, and a load of a cell that is not owned, which fail at the memory of capacity zero, with
the exhausted memory and with undefined behaviour, so that `hterm` fails for every specification
of them from nothing whose guard that memory meets; the allocation with room, which admits no
failure, two allocations in sequence from room for two, and a store into an owned cell; a counted
loop through `lvcgen` under {name FVM.Memory.termQE}`termQE`, and the termination of a call whose
big step is that loop, with every outcome but a trap (an exit or a memory trap) bad; and that no
triple under {name FVM.Memory.termQE}`termQE` proves a loop that allocates at every round, from
the memory of capacity one.

{docstring FVM.Memory.termQE}

{docstring FVM.Memory.LTriple.memOpTerm}

{docstring FVM.Memory.LTriple.terminatesTerm}
