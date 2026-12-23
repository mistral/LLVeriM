import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Thread`" =>
%%%
tag := "memory-layer-fvmmemorythread"
%%%

The running thread's state ({ref "memory-layer-the-running-threads-state"}[The running thread's
state]).

- Threaded access: {name}`FVM.Memory.getT`, {name}`FVM.Memory.setT`, {name}`FVM.Memory.memOpT`;
  {name}`FVM.Memory.LTriple.getT`, {name}`FVM.Memory.LTriple.setT`,
  {name}`FVM.Memory.LTriple.memOpT`.
- Unknown code: {name}`FVM.Memory.memBlind_getT`, {name}`FVM.Memory.memBlind_setT`,
  {name}`FVM.Memory.ViaRun.memOpT`; {name}`FVM.Memory.ThPres`, {name}`FVM.Memory.Grows`,
  {name}`FVM.Memory.ThreadOk`; {name}`FVM.Memory.KeepsJ`, {name}`FVM.Memory.KeepsJAll`,
  {name}`FVM.Memory.keepsJ_memOpT`, {name}`FVM.Memory.ViaRunOk.keepsJ`,
  {name}`FVM.Memory.ViaRunOk.keepsT`; {name}`FVM.Memory.ViaRunT`, {name}`FVM.Memory.ViaRunT.access`,
  {name}`FVM.Memory.ViaRunT.pres`, {name}`FVM.Memory.ViaRunT.bind`, {name}`FVM.Memory.ViaRunT.iter`,
  {name}`FVM.Memory.ViaRunT.tryCatch`, {name}`FVM.Memory.ViaRunT.keepsJ`.

In more detail:

- A threaded access is unknown code when the two lenses are disjoint and their writes commute
  ({name FVM.Memory.ViaRun.memOpT}`ViaRun.memOpT`).
- Threaded unknown code is the one inductive of unknown code,
  {name FVM.Memory.ViaRunOk}`ViaRunOk`, with {name FVM.Memory.ThreadOk}`ThreadOk` as its other
  steps: threaded accesses whose family a parameter admits, and steps blind to the memory that end
  on every run and leave the thread's state alone. It keeps a joint invariant `J` that its admitted
  bare requests keep at every thread's state and its admitted families keep, besides the model's
  invariant and the facts on the global part that the rely keeps
  ({name FVM.Memory.ViaRunOk.keepsJ}`ViaRunOk.keepsJ`, from `keepsI`). Two shapes of code use it.
  Code with any bare request and families that only grow the thread's state keeps every fact on
  the thread's state that growth keeps ({name FVM.Memory.ViaRunOk.keepsT}`ViaRunOk.keepsT`).
  {name FVM.Memory.ViaRunT}`ViaRunT` keeps a joint invariant `J`; a bare request at another
  thread's state could break `J`, for instance by recording another count, so it must keep `J` at
  every thread's state ({name FVM.Memory.KeepsJAll}`KeepsJAll`).
- An observation of the context is kept at a fixed thread's state; the thread's next observation,
  at its new state, is another request, which may answer differently at a cell that the step did
  not touch.
- A family generic in the request it carries would live in `Type 1`, which `Op : Type → Type` does
  not take, so a model writes its threaded families itself.

Tests: `FVM.Tests.Core.Memory.Thread` builds a memory of histories, one list of messages per
location, accessed by a thread whose state is an identity and a count of events, each write
recording them. The instance is lawful and read-deterministic. The tests apply the threaded rule to
a write, and show the facts that each shape of code keeps: a fact on the thread's identity, and an
invariant that joins the memory and the thread's state.

{docstring FVM.Memory.memOpT}

{docstring FVM.Memory.LTriple.memOpT}

{docstring FVM.Memory.ThreadOk}

{docstring FVM.Memory.ViaRunT}

{docstring FVM.Memory.ViaRunT.keepsJ}
