import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Model`" =>
%%%
tag := "memory-layer-fvmmemorymodel"
%%%

The interface and its laws ({ref "memory-layer-memory-models"}[Memory models]).

- Data: {name}`FVM.Memory.MemModel`, {name}`FVM.Memory.Footprint`,
  {name}`FVM.Memory.Footprint.empty`.
- Laws: {name}`FVM.Memory.LawfulMemModel`, {name}`FVM.Memory.ReadDetMemModel`,
  {name}`FVM.Memory.CoherentMemModel`; {name}`FVM.Memory.ReadDetMemModel.readDet_symm`,
  {name}`FVM.Memory.ReadDetMemModel.readDet_error`, {name}`FVM.Memory.CoherentMemModel.fresh`.
- Effects: {name}`FVM.Memory.MemModel.EffectAgree`, {name}`FVM.Memory.MemModel.OutcomeAgree`.
- Facts that help an instance prove read determinism: two steps that change nothing have agreeing
  effects when the states agree on the global part and the write footprint
  ({name}`FVM.Memory.MemModel.EffectAgree.of_id`); so do two steps whose first keeps every cell and
  record, under a footprint that writes nothing, when their new global parts are equal
  ({name}`FVM.Memory.MemModel.EffectAgree.of_sameView`); agreement carries over to start states
  with the same cells and the same existing records
  ({name}`FVM.Memory.MemModel.EffectAgree.of_pre`); a step that keeps which cells exist creates
  none ({name}`FVM.Memory.MemModel.not_created`).

:::table +header
*
  * field
  * what it is
*
  * {name FVM.Memory.MemModel.run}`run`
  * the handler: a request `o : Op β` and a state give an answer of type `β` and a new state, or an
    error of type `Err`
*
  * {name FVM.Memory.MemModel.init}`init`
  * an initial state
*
  * {name FVM.Memory.MemModel.cell?}`cell?`
  * the content of a cell `l : Loc` at a state, or {name Option.none}`none` if there is no such cell
*
  * {name FVM.Memory.MemModel.blkOf}`blkOf`
  * the memory block of a cell, the same in every state
*
  * {name FVM.Memory.MemModel.info?}`info?`
  * the record of a memory block at a state, or {name Option.none}`none` if there is none
*
  * {name FVM.Memory.MemModel.glob}`glob`
  * the global part of a state, of type `Γ`
*
  * {name FVM.Memory.MemModel.fp}`fp`
  * the footprint of a request at a state ({name}`FVM.Memory.Footprint`): the cells and records
    that it may read, and those that it may write
*
  * {name FVM.Memory.MemModel.Wf}`Wf`
  * the invariant of the model
*
  * {name FVM.Memory.MemModel.GRel}`GRel`
  * the rely: how a successful request may move the global part
*
  * {name FVM.Memory.MemModel.kind}`kind`
  * the error classifier: the error kind of each error
:::

A footprint has no part for creation. In a coherent model, a created cell lies in a memory block
whose record the request writes, or which had no record
({name FVM.Memory.CoherentMemModel.create_covered}`create_covered`); a created record needs no
part, since the frame law on records constrains only existing records; and read determinism fixes
the created cells and records whatever the footprint
({name FVM.Memory.MemModel.EffectAgree.created}`EffectAgree.created`,
{name FVM.Memory.MemModel.EffectAgree.createdRec}`EffectAgree.createdRec`). The empty footprint
suits a request that fails before it reads anything, or a creation that reads where the new memory
block goes off the global part.

Read determinism is symmetric, so the created items agree both ways, and it fixes an error by the
read footprint and the global part. Its cost to a model: where a request puts a new item, or
whether an access is in bounds, must be an argument of the request, or be read from the global part
or from an item in the read footprint, and a created content must be determined. The frame law
{name FVM.Memory.LawfulMemModel.wf_init}`wf_init` also makes the invariant inhabited. With
coherence, a memory block whose record a request creates had no cells.

Tests: `FVM.Tests.Core.Memory.Toy` is an instance of the three type classes, with requests on memory
blocks: a load, a load checked against the bounds that traps, a store, an allocation that can be
exhausted, an operation that grows a memory block, and a free. `FVM.Tests.Core.Memory.Model` runs it
from an empty state, shows each law's interesting case and each of the toy's error kinds
({name FVM.Memory.ErrKind.ub}`ub`, {name FVM.Memory.ErrKind.trap}`trap` and
{name FVM.Memory.ErrKind.exhausted}`exhausted`), applies the derived and generic facts at its
steps, and shows that every handler satisfies the three type classes when there are no cells and
no records, the global part is the whole state, the invariant {name}`True` and the rely admits every
move.

`FVM.Tests.Core.Memory.Wasm` is a second instance, WebAssembly's linear memories: a memory block per
memory, a byte per cell and the memory's size in pages as its record, with loads and stores of 1, 2,
4 or 8 bytes, the size, a growth that fails past the memory's largest size or when its argument,
which the language decodes from an oracle, refuses it, a fill, a copy and an allocation. Its error
kinds are {name FVM.Memory.ErrKind.trap}`trap`, for an access out of bounds, and
{name FVM.Memory.ErrKind.ub}`ub`, for an address with no memory, which no valid WebAssembly
configuration names: WebAssembly has no undefined behaviour, and the kind is the model's choice.
`FVM.Tests.Core.Memory.Wasm.LinearLaws` proves the three type classes for it, and
`FVM.Tests.Core.Memory.Wasm.LinearExamples` runs it from an empty state: little-endian loads and
stores, traps, growths that succeed and fail, overlapping copies, and a trap that read determinism
carries to every invariant state with the same global part and the same record for the loaded memory
({name FVM.Memory.ReadDetMemModel.readDet_error}`readDet_error`).

{docstring FVM.Memory.MemModel}

{docstring FVM.Memory.Footprint}

{docstring FVM.Memory.LawfulMemModel}

{docstring FVM.Memory.ReadDetMemModel}

{docstring FVM.Memory.CoherentMemModel}

{docstring FVM.Memory.MemModel.EffectAgree}
