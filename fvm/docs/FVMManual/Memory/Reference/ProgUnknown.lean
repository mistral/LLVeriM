import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.ProgUnknown`" =>
%%%
tag := "memory-layer-fvmmemoryprogunknown"
%%%

The lens and unknown code ({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory],
{ref "memory-layer-unknown-code"}[Unknown code]).

- The lens: {name}`FVM.Memory.Lens`, {name}`FVM.Memory.Lens.self`, {name}`FVM.Memory.LensDisjoint`;
  {name}`FVM.Memory.memOp`, {name}`FVM.Memory.run_memOp`, {name}`FVM.Memory.wp_memOp`,
  {name}`FVM.Memory.memOp_self`.
- Steps and facts outside the memory: {name}`FVM.Memory.MemPres`, {name}`FVM.Memory.MemIndep`,
  {name}`FVM.Memory.memPres_decode`, {name}`FVM.Memory.memPres_emit`; {name}`FVM.Memory.MemBlind`,
  {name}`FVM.Memory.MemBlind.memPres`, {name}`FVM.Memory.memBlind_decode`,
  {name}`FVM.Memory.memBlind_emit`.
- Settled reads as programs: {name}`FVM.Memory.readSettled`, {name}`FVM.Memory.run_readSettled`,
  {name}`FVM.Memory.memPres_readSettled`, {name}`FVM.Memory.readSettled_noDiv`,
  {name}`FVM.Memory.readSettled_steps`.
- Unknown code: {name}`FVM.Memory.ViaRunOk`, {name}`FVM.Memory.ViaRun`,
  {name}`FVM.Memory.ViaRun.op`, {name}`FVM.Memory.ViaRun.pres`, {name}`FVM.Memory.ViaRun.bind`,
  {name}`FVM.Memory.ViaRun.iter`, {name}`FVM.Memory.ViaRun.tryCatch`,
  {name}`FVM.Memory.ViaRun.decode`, {name}`FVM.Memory.ViaRun.emit`;
  {name}`FVM.Memory.ViaRunOk.keepsI`,
  {name}`FVM.Memory.keeps_memOp`, {name}`FVM.Memory.keeps_pres`,
  {name}`FVM.Memory.ViaRun.keeps_inv`, {name}`FVM.Memory.ViaRun.keeps`,
  {name}`FVM.Memory.ViaRun.rely_inv`, {name}`FVM.Memory.ViaRun.rely`,
  {name}`FVM.Memory.ViaRunOk.rely`.

In more detail:

- The lens laws: reading after writing gives what was written, writing what was read changes
  nothing, and the last write wins. Two lenses are disjoint when writing through either leaves
  what the other reads, as the lenses of the memory and of the running thread's state are.
- A fact `F` on the other components of the language state passes a request when replacing the
  memory keeps it, `MemIndep L F`; the rule {name FVM.Memory.LTriple.memOpF}`LTriple.memOpF`
  asks it.
- {name FVM.Memory.ViaRun.keeps_inv}`ViaRun.keeps_inv` and
  {name FVM.Memory.ViaRun.rely_inv}`ViaRun.rely_inv` hold for a divergence postcondition admissible
  wherever their facts hold; {name FVM.Memory.ViaRun.keeps}`ViaRun.keeps` and
  {name FVM.Memory.ViaRun.rely}`ViaRun.rely` are their forms for one admissible after every
  history.
- Unknown code is one inductive, `ViaRunOk L ι Req Ok x`, whose two leaves are parameters: the
  requests that `Req` admits, and the other steps that `Ok` admits, such as steps that emit only
  safe events; they may read the memory unless `Ok` excludes it.
  {name FVM.Memory.ViaRun}`ViaRun` is its case of every request and of steps blind to the memory
  that end on every run; the threaded form {name FVM.Memory.ViaRunT}`ViaRunT` is another case. Each
  case is an `abbrev`, which restates the constructors whose form differs, and `bind`, `iter` and
  `tryCatch`, so that the leaves inside a part resolve to its own forms.
- Code of {name FVM.Memory.ViaRunOk}`ViaRunOk` keeps an invariant that every admitted request and
  every `Ok` step keep ({name FVM.Memory.ViaRunOk.keepsI}`ViaRunOk.keepsI`, the layer's one
  induction on unknown code), given three conditions: the raised errors meet the outcome
  postcondition, a caught error restores the invariant, and the divergence postcondition is
  admissible after every history that the invariant allows. When its `Ok` steps end on every run
  and leave the memory alone, it also moves the global part within the rely
  ({name FVM.Memory.ViaRunOk.rely}`ViaRunOk.rely`), a fact about its own run, not about what those
  steps read while other code runs between them.

Tests: `FVM.Tests.Core.Memory.ProgUnknown` puts the toy memory in a language state with oracle
counters beside it, and shows: a fact on the counters passing a request; unknown code that reads an
environment answer then stores, or loops, and what it keeps; code whose other steps emit only safe
events, whose diverging runs have a safe trace; a settled read made outside the handler; and the
edges of the definitions, a diverging step whose events read the memory being blind.

{docstring FVM.Memory.Lens}

{docstring FVM.Memory.memOp}

{docstring FVM.Memory.MemBlind}

{docstring FVM.Memory.ViaRun}

{docstring FVM.Memory.ViaRunOk}

{docstring FVM.Memory.ViaRunOk.keepsI}

{docstring FVM.Memory.ViaRun.keeps_inv}

{docstring FVM.Memory.ViaRun.rely_inv}

{docstring FVM.Memory.readSettled}
