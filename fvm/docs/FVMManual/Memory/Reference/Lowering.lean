import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Lowering`" =>
%%%
tag := "memory-layer-fvmmemorylowering"
%%%

A memory over the shared part of a split state
({ref "memory-layer-a-memory-over-the-shared-part"}[A memory over the shared part]). It imports
`FVM.Core.Memory.ProgUnknown`, for its lenses.

- The split: {name}`FVM.Memory.Lens.comp`, {name}`FVM.Memory.MemSplit`,
  {name}`FVM.Memory.MemSplit.sharedL`, {name}`FVM.Memory.MemSplit.threadL`,
  {name}`FVM.Memory.MemSplit.disjoint`.
- Lowered requests: {name}`FVM.Memory.Low`, {name}`FVM.Memory.Low.plain`,
  {name}`FVM.Memory.Low.thr`, {name}`FVM.Memory.Low.run`, {name}`FVM.Memory.Low.run_ok`.
- The lowering: {name}`FVM.Memory.Lowering`, {name}`FVM.Memory.Lowering.model`,
  {name}`FVM.Memory.Lowering.Fits`, {name}`FVM.Memory.Lowering.wf_low_nil`.
- The laws at an invariant: {name}`FVM.Memory.FrameLawsAt`, {name}`FVM.Memory.ReadDetAt`,
  {name}`FVM.Memory.CoherentAt`.
- The transfer: {name}`FVM.Memory.Lowering.lawful`, {name}`FVM.Memory.Lowering.readDet`,
  {name}`FVM.Memory.Lowering.coherent`; {name}`FVM.Memory.Lowering.Fits.cell_shared`,
  {name}`FVM.Memory.Lowering.Fits.info_shared`, {name}`FVM.Memory.Lowering.Fits.gsh_shared`,
  {name}`FVM.Memory.Lowering.Fits.swf_shared`.

In more detail:

- {name FVM.Memory.Lens.comp}`Lens.comp` reaches a component of a component, such as a part of the
  memory inside the language state.
- The split is a {name FVM.Memory.MemSplit}`MemSplit`; the lowering's fixed thread part is its
  field {name FVM.Memory.Lowering.nil}`nil`, the map to the shared global part
  {name FVM.Memory.Lowering.gsh}`gsh`, the shared invariant {name FVM.Memory.Lowering.SWf}`SWf`,
  and the new memory's rely {name FVM.Memory.Lowering.GRelS}`GRelS`.
- A plain request ({name FVM.Memory.Low.plain}`Low.plain`) runs at a fixed thread part, usually
  {name FVM.Memory.Lowering.nil}`nil`, and drops the new thread part; a threaded one
  ({name FVM.Memory.Low.thr}`Low.thr`) runs at the thread part that it carries and answers the new
  thread part with its answer. Which requests are which is the language's choice.
- The new memory keeps the whole memory's {name FVM.Memory.MemModel.blkOf}`blkOf` and error
  classifier; its initial state is the shared part of the whole memory's, and its footprints are
  those of the lowered request at its thread part.
- {name FVM.Memory.Lowering.Fits}`Fits` asks that the cells, the records, the shared global part
  and the shared invariant read only the shared part; that, at a fixed thread part, the shared
  global part determine the whole memory's global part; that the whole memory's global part
  determine the thread part; that the whole memory's invariant give the shared one, and its rely the
  new memory's rely, a preorder; and that every lowered request keep the shared invariant at its
  thread part, which is the whole memory's
  {name FVM.Memory.LawfulMemModel.wf_run}`wf_run` for a request at
  {name FVM.Memory.Lowering.nil}`nil`, when the full invariant gives the shared one and, at
  {name FVM.Memory.Lowering.nil}`nil`, the shared invariant gives the full one
  ({name FVM.Memory.Lowering.wf_low_nil}`Lowering.wf_low_nil`).
- {name FVM.Memory.Lowering.coherent}`Lowering.coherent` does not take the whole memory's
  {name}`FVM.Memory.LawfulMemModel`. Read determinism's transfer also takes the frame laws at the
  shared invariant, since it builds on them.

Tests: `FVM.Tests.Core.Memory.Lowering` splits the toy memory into itself and a trivial thread part
(`Unit`), with every request plain, and gives the new memory the toy's three type classes through
the transfer, from the toy's laws at its own invariant; for the toy, a plain request's lowered run
is the toy's run. A product of two states, split into its components, checks the two lenses, their
disjointness and a lens through a lens.

{docstring FVM.Memory.MemSplit}

{docstring FVM.Memory.Low}

{docstring FVM.Memory.Lowering}

{docstring FVM.Memory.Lowering.model}

{docstring FVM.Memory.Lowering.Fits}

{docstring FVM.Memory.Lowering.readDet}
