import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Receptive`" =>
%%%
tag := "bindings-memorybindingdrfreceptive"
%%%

Which reads of a program may return any value ({ref "bindings-receptive-reads"}[Receptive reads]).

- {name}`FVM.Memory.Binding.Receptive` `runs rcv`: in the label functions `runs`, a thread's last
  event, if it is a read that `rcv` selects and no event joins the thread, may return any value, its
  label replaced by one of the same kind, mode and location ({name}`FVM.Concurrency.Lab.Recv`).
- {name}`FVM.Memory.Binding.Receptive.mono`: receptive at more reads is receptive at fewer.
- A program's receptive reads are its field {name FVM.Memory.Binding.GraphProg.rcv}`rcv`, which
  includes the plain reads ({name FVM.Memory.Binding.GraphProg.plain_rcv}`plain_rcv`, proved by
  default), and its property P2 is {name FVM.Memory.Binding.GraphProg.recv}`recv`
  (`FVM.Libraries.Memory.Binding.DRF.Program`).

Tests: `FVM.Tests.Memory.Binding.DRF.Receptive` makes every read of a straight-line program
receptive, and applies DRF-SC to it.

{docstring FVM.Memory.Binding.Receptive}
