import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.BodyCall`" =>
%%%
tag := "memory-layer-fvmmemorybodycall"
%%%

The body view's steps that create, drop or hand over atoms
({ref "memory-layer-the-body-view"}[The body view]). It imports `FVM.Core.Memory.Body`.

- The general step: {name}`FVM.Memory.LTriple.bodySpecV`, and its form with literal lists,
  {name}`FVM.Memory.LTriple.bodySpecVLit`.
- A new atom in front: {name}`FVM.Memory.LTriple.bodySpecNew`; no atom, the answer free:
  {name}`FVM.Memory.LTriple.bodySpec0V`.
- Atoms dropped: {name}`FVM.Memory.LTriple.bodySpecDrop`,
  {name}`FVM.Memory.LTriple.bodySpecDropLit`.
- A callee's local triple: {name}`FVM.Memory.LTriple.bodySpecCall`,
  {name}`FVM.Memory.LTriple.bodySpecCallLit`, {name}`FVM.Memory.LTriple.bodySpecCallAt`,
  {name}`FVM.Memory.LTriple.bodySpecCallAtLit`.
- Lists of atoms: {name}`FVM.Memory.sepList_mid`, {name}`FVM.Memory.sep_swap_out`.

In more detail:

- In {name FVM.Memory.LTriple.bodySpecV}`LTriple.bodySpecV`, the atoms `As` at position `|l₁|`
  become `Bs v`, `v` the answer, and the step may fail with an error that the body's error assertion
  takes whatever the atoms. The other forms are particular steps: a step that creates an atom (an
  allocation, whose answer is the new block), one that touches no atom (a read of an oracle), one
  whose result the body drops, since ownership is affine (the blocks that the pop of a call frame
  frees); the last two allow no error.
- A callee's local triple is stated from its entry state `s₀`, so that its postcondition can say
  what the call keeps of the caller's state; the other atoms and `R` go beside it, and its error
  assertion is read by the body's.
- The forms with `Lit` state the lists before and after the step literally, each equal to the
  positional form by `rfl`, so that the walk meets the body's state as it is in the context.

Tests: `FVM.Tests.Core.Memory.Body` states the call's form at the Wasm instance.

{docstring FVM.Memory.LTriple.bodySpecV}

{docstring FVM.Memory.LTriple.bodySpecCall}
