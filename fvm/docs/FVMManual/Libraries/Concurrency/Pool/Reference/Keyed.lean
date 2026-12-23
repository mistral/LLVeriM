import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Keyed`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolkeyed"
%%%

Keyed re-orderings, re-labelled oracles, and assembling the oracles of the moves
({ref "pool-layer-keyed-re-orderings"}[Keyed re-orderings],
{ref "pool-layer-re-labelled-oracles"}[Re-labelled oracles]).

- Keys: {name}`FVM.Concurrency.PoolEv.keys`, {name}`FVM.Concurrency.keysOf`,
  {name}`FVM.Concurrency.Named`, {name}`FVM.Concurrency.Prog.KeyBlind`,
  {name}`FVM.Concurrency.KAgree`, {name}`FVM.Concurrency.keySys`;
  {name}`FVM.Concurrency.Prog.Blind.keyBlind`, {name}`FVM.Concurrency.keyClosed`,
  {name}`FVM.Concurrency.PostUB.Reports.of_keyBlocks`.
- Re-labelled oracles: {name}`FVM.Concurrency.Prog.KeyRelabel`,
  {name}`FVM.Concurrency.Prog.RedrawOn`, {name}`FVM.Concurrency.Prog.KeyRelabelOn`,
  {name}`FVM.Concurrency.MultiRuns`, {name}`FVM.Concurrency.relSysOn`,
  {name}`FVM.Concurrency.Prog.Assembles`; {name}`FVM.Concurrency.Prog.KeyBlind.keyRelabelOn`,
  {name}`FVM.Concurrency.relClosedOn`, {name}`FVM.Concurrency.PostUB.Reports.of_relabelOn`.
- Assembling: {name}`FVM.Concurrency.MultiRuns.assemble`,
  {name}`FVM.Concurrency.Prog.TickLocal.assembles`,
  {name}`FVM.Concurrency.Prog.TickLocalOn.assembles`,
  {name}`FVM.Concurrency.PostUB.Reports.of_relabel_ticksOn`.

A program meets the conditions of re-labelled oracles ({name}`FVM.Concurrency.Prog.KeyRelabel`)
when:

- from two memories that agree at the keys that a step's own and memory events name, the outcome
  of a step without an error from the first is drawn from the second at some oracle, and the step
  leaves the memory's parts at the other keys as they were;
- from two memories that agree at every key, a step's error from the first is drawn from the second
  at some oracle;
- a step blocks only on constant predicates.

The conditions on re-labelled oracles are asked of the controls that a predicate admits, and the
steps from those end at admitted controls ({name}`FVM.Concurrency.Prog.KeyRelabelOn`,
{name}`FVM.Concurrency.Prog.RedrawOn`), from a start whose controls are admitted
({name}`FVM.Concurrency.Cfg.CtlOk`). A control may carry a predicate to block on that is not
constant, such as a wait's, which no step from an admitted control need create. Admitting every
control is the plain case; asked of every control, the conditions are
{name FVM.Concurrency.Prog.KeyRelabel}`Prog.KeyRelabel`, which a program whose controls may carry
any predicate fails. Each move of the re-ordered run runs at its own pool oracle
({name}`FVM.Concurrency.MultiRuns`, {name}`FVM.Concurrency.relClosedOn`); when the instance
assembles them, a report by truncation is a report by truncation at a re-labelled oracle
({name}`FVM.Concurrency.PostUB.Reports.of_relabelOn`). A keyed program draws the same choices at the
same oracle ({name}`FVM.Concurrency.Prog.KeyBlind.keyRelabelOn`), and a program whose threads read
their oracles at counters of their own assembles ({name}`FVM.Concurrency.Prog.TickLocal.assembles`,
{name}`FVM.Concurrency.PostUB.Reports.of_relabel_ticksOn`).

Tests: `FVM.Tests.Concurrency.Pool.Keyed` has a program that reads its memory at the keys its
events name, and whose check fails on the memory with no event; a program that draws a choice from a
part that no event names, again at another oracle, and is not keyed; the program of the blind tests
that reads its oracle at its thread's own counter, whose re-ordered run is reported at a re-labelled
oracle and at no run of its own oracle; and a program that blocks on a predicate that is not
constant from one control, which its runs never reach.

{docstring FVM.Concurrency.Prog.KeyBlind}

{docstring FVM.Concurrency.keyClosed}

{docstring FVM.Concurrency.Prog.KeyRelabelOn}

{docstring FVM.Concurrency.Prog.Assembles}

{docstring FVM.Concurrency.PostUB.Reports.of_relabelOn}
