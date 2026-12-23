import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Body`" =>
%%%
tag := "memory-layer-fvmmemorybody"
%%%

The body view: a body proved over the whole state beside one assertion, inside a local triple
({ref "memory-layer-the-body-view"}[The body view]). It imports `FVM.Core.Memory.Prog` and the
graph rules from an entry (`FVM.Core.Logic.Contracts`).

- The body's state: {name}`FVM.Memory.Body`, over the separating conjunction of a list of atoms,
  {name}`FVM.Memory.sepList` ({name}`FVM.Memory.sepList_perm`, {name}`FVM.Memory.sepList_append`,
  {name}`FVM.Memory.sepList_one`, {name}`FVM.Memory.sepList_two`); its entry and exit
  {name}`FVM.Memory.Body.ofPre`, {name}`FVM.Memory.Body.toPost`, {name}`FVM.Memory.Body.ofPre1`,
  {name}`FVM.Memory.Body.toPost1`, {name}`FVM.Memory.Body.of`, {name}`FVM.Memory.Body.to`, and a
  fact of its first atom, {name}`FVM.Memory.Body.head_fact`.
- Local triples as plain triples on the body's state: {name}`FVM.Memory.LTriple.bodySpecAt`,
  {name}`FVM.Memory.LTriple.bodySpec`, {name}`FVM.Memory.LTriple.bodySpec0`.
- The local triple from the body: {name}`FVM.Memory.LTriple.ofBody`; a control-flow graph,
  {name}`FVM.Memory.LTriple.runBM_body`, with a cut map from its functional part,
  {name}`FVM.Memory.cutBody`; with a cut map indexed by a ghost,
  {name}`FVM.Memory.LTriple.runBM_body_ghost_wf`, {name}`FVM.Memory.LTriple.runBM_body_ghost`.
- The frame lemma of one request over the whole memory: {name}`FVM.Memory.LocalG.body_ok`,
  {name}`FVM.Memory.LocalG.body_err`.
- Facts beside: {name}`FVM.Memory.own_sep_pure`, {name}`FVM.Memory.wp_mono_at`.

In more detail:

- {name FVM.Memory.Body}`Body` is a structure, so that a walk carries the owned memory as one
  hypothesis: the memory model's invariant at the memory that the lens reaches, `R` beside the atoms
  owned there, and the facts on the state.
- {name FVM.Memory.LTriple.bodySpecAt}`LTriple.bodySpecAt` takes a local triple whose atom `A`
  becomes `A'`, stated beside every assertion `F`, with a side condition `C` and its answer fixed to
  `e`: the atom sits at position `|l₁|` of the list, the others go beside it, and the plain triple
  holds at every postcondition `Q`, the rest of the program from the new body's state. The local
  triple rules out failure: its error assertion is `False`, so the plain triple holds at any error
  assertion.
- {name FVM.Memory.LTriple.runBM_body}`LTriple.runBM_body` is the program-logic layer's
  {name}`FVM.runBM_total_entry` beside each assertion `R`, its cut map a plain assertion that may
  depend on `R`; {name FVM.Memory.cutBody}`cutBody` fills the hole of a cut map's functional part
  with the body's state, as {name FVM.Memory.cutOf}`cutOf` does with the facts and the owned
  resource.
- {name FVM.Memory.LTriple.runBM_body_ghost_wf}`LTriple.runBM_body_ghost_wf` is
  {name}`FVM.runBM_total_entry_ghost_wf` beside each assertion `R`. A measure on jumps reads only
  the label and the arguments, so it cannot see a counter that the blocks keep in memory when the
  jumps pass nothing along ({ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]). The
  cut map takes an index `n` instead, which it ties to the counter: the precondition gives the cut
  map at the entry at some index, and each block entered at `n` returns or jumps into the cut map at
  a smaller index in a well-founded order. Where the program-logic layer's rule asks joins over
  the index, this one asks existentials, which a proof gives directly.
  {name FVM.Memory.LTriple.runBM_body_ghost}`LTriple.runBM_body_ghost` is the rule at the order
  of {name}`Nat`. Both are provisional, as the ghost forms of the program-logic layer's rules are.
- {name FVM.Memory.LocalG.body_ok}`LocalG.body_ok` is the frame condition that a proof over the
  whole state otherwise states by hand per request: from its guarded locality and the memory model's
  laws, a request that succeeds keeps the invariant, gives the postcondition beside `R`, and moves
  the global part as the request's guarded locality says.

Tests: `FVM.Tests.Core.Memory.Body` states the body view's main rules at the Wasm instance
(`FVM.Tests.Core.Memory.Wasm`): the local triple from a body, the forms of a request and of a call,
the functions of one block and the frame lemma, over any language state with a lens onto the store,
the ghost forms of the graph rule (one at `Measure.lexNat`'s order, for a loop with two phases), and
a body's state at the empty store; `FVM.Tests.Core.Memory.BodyWalk` proves a two-block program
through the body walk ({ref "memory-layer-fvmmemorybodywalk"}[reference]).

{docstring FVM.Memory.Body}

{docstring FVM.Memory.LTriple.bodySpecAt}

{docstring FVM.Memory.LTriple.runBM_body}

{docstring FVM.Memory.LTriple.runBM_body_ghost_wf}
