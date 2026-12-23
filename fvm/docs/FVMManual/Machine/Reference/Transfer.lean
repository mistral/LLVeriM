import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Transfer`" =>
%%%
tag := "machine-layer-fvmmachinetransfer"
%%%

Contracts moved from the big step to the machine
({ref "machine-layer-contracts-on-the-big-step"}[Contracts on the big step]), with `Std.WP` triples
for any {name Std.WP.WPMonad}`WPMonad` that has the machine's order type classes. Each theorem has a
one-way form and, for some, an `iff` form, by the kind of configuration:

- the big-step meaning of any configuration: {name}`FVM.transfer`, {name}`FVM.transfer_iff`;
- a call on the empty stack, the last step of the proof pipeline: {name}`FVM.transfer_nil`,
  {name}`FVM.transfer_nil_iff`;
- a call above a stack: {name}`FVM.transfer_call`, {name}`FVM.transfer_cons`;
- a {name FVM.MState.ret}`ret` configuration: {name}`FVM.transfer_ret` for a stack,
  {name}`FVM.transfer_ret_cons` for one suspended frame;
- a running frame: {name}`FVM.transfer_exec`, {name}`FVM.transfer_exec_nil`;
- the machine's continuation on the empty stack: {name}`FVM.triple_resumeM_nil`.

Tests: `FVM.Tests.Core.Machine.Transfer` proves a contract on the big step, moves it to the machine,
composes it above a suspended frame, and proves a suspended frame's own contract.

{docstring FVM.transfer}

{docstring FVM.transfer_iff}

{docstring FVM.transfer_nil}

{docstring FVM.transfer_nil_iff}

{docstring FVM.transfer_call}

{docstring FVM.transfer_cons}

{docstring FVM.transfer_ret}

{docstring FVM.transfer_ret_cons}

{docstring FVM.transfer_exec}

{docstring FVM.transfer_exec_nil}

{docstring FVM.triple_resumeM_nil}
