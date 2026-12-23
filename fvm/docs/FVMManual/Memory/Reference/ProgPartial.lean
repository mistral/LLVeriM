import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.ProgPartial`" =>
%%%
tag := "memory-layer-fvmmemoryprogpartial"
%%%

The forms of the local triple's fixpoint rules that a proof of partial correctness uses
({ref "memory-layer-partial-correctness"}[Partial correctness]). It imports
`FVM.Core.Memory.Prog`.

- At {name FVM.DivPost.«partial»}`DivPost.partial`: {name}`FVM.Memory.LTriple.iter_partial`,
  {name}`FVM.Memory.LTriple.runBM_partial`, {name}`FVM.Memory.LTriple.rec_partial`.
- Control-flow graphs from blocks proved apart, with no measure: a block's postcondition
  {name}`FVM.Memory.blockPostP` and its contract {name}`FVM.Memory.BlockTripleP`;
  {name}`FVM.Memory.LTriple.runBM_of`, {name}`FVM.Memory.LTriple.runBM_partial_of`,
  {name}`FVM.Memory.LTriple.runBM_partial_entry`.
- Recursive functions with contracts indexed by a logical call:
  {name}`FVM.Memory.LTriple.rec_ghost`, {name}`FVM.Memory.LTriple.rec_partial_ghost`, and the
  admissibility of their motive, {name}`FVM.Memory.LTriple.admissible_family`.
- A program below another: {name}`FVM.Memory.LTriple.of_le_partial`.

In more detail:

- The rules at {name FVM.DivPost.«partial»}`DivPost.partial` are the rules of
  `FVM.Core.Memory.Prog` with the admissibility side condition discharged once
  ({name}`FVM.divOK_partial`).
- {name FVM.Memory.LTriple.runBM_of}`LTriple.runBM_of` holds for any divergence postcondition
  admissible after every history that the cut map allows, such as trace safety with a safe history
  in the cut map ({name}`FVM.Memory.always_adm_of_inv`). Its blocks are stated at
  {name FVM.Memory.BlockTripleP}`BlockTripleP`: from the cut map at the block's jump to a jump into
  the cut map, or a return in the graph's postcondition. It is
  {name FVM.Memory.BlockTriple}`BlockTriple` without the measure, and `lvcgen` sees through
  {name FVM.Memory.blockPostP}`blockPostP` as through {name FVM.Memory.blockPost}`blockPost`.
- {name FVM.Memory.LTriple.rec_ghost}`LTriple.rec_ghost` states the contracts of `f` over a type
  `A` of logical calls, each running `f (tgt a)`: the arguments together with ghosts, such as the
  caller's history, which the postcondition can then relate to the final state.
  {name FVM.Memory.LTriple.rec}`LTriple.rec` is the case `tgt = id`. The induction is on the
  contracts of all logical calls and all assertions beside them at once, whose admissibility is
  {name FVM.Memory.LTriple.admissible_family}`LTriple.admissible_family`.
- {name FVM.Memory.LTriple.of_le_partial}`LTriple.of_le_partial`: a program below `y` in the order
  of {name FVM.SemM}`SemM`, such as a candidate in a fixpoint induction whose step knows that the
  candidate is below the fixpoint ({name}`FVM.callBig_induct_le`), meets every
  triple at {name FVM.DivPost.«partial»}`DivPost.partial` that `y` meets, since a halted run of it
  is a halted run of `y`. Only a partial triple crosses the order: a program below another may
  diverge where the other returns.

Tests: `FVM.Tests.Core.Memory.ProgPartial` proves, on the toy language of
`FVM.Tests.Core.Memory.ProgUnknown`: the countdown's loop at
{name FVM.DivPost.«partial»}`DivPost.partial`; each block of a two-block graph at
{name FVM.Memory.BlockTripleP}`BlockTripleP` by `lvcgen`, then the graph from its blocks, from its
entry and through the `match` form; the countdown as a recursive function, with contracts indexed
by the call and a ghost history, and without the ghost; trace safety through a recursion that emits
events, under {name FVM.DivPost.always}`DivPost.always`; and the triple of the program that never
ends, from a store's, through {name FVM.Memory.LTriple.of_le_partial}`LTriple.of_le_partial`.

{docstring FVM.Memory.LTriple.runBM_of}

{docstring FVM.Memory.LTriple.rec_ghost}

{docstring FVM.Memory.LTriple.of_le_partial}
