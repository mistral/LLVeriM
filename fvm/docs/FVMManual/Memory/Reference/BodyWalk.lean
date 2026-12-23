import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.BodyWalk`" =>
%%%
tag := "memory-layer-fvmmemorybodywalk"
%%%

The body walk, a deterministic walker over a body's whole state
({ref "memory-layer-the-body-view"}[The body view]), its attributes `@[bwalk_spec]` and
`@[bwalk_unfold]`, and its rules. It imports `Lean`, `FVM.Core.Memory.Body`,
`FVM.Core.Memory.VCGen` and the Floyd rules (`FVM.Core.Logic.Floyd`).

- The walk: {name}`FVM.Memory.BodyWalk.start`, with a configuration
  {name}`FVM.Memory.BodyWalk.Config` built by {name}`FVM.Memory.BodyWalk.Config.make`; the
  specifications given to it elaborated by {name}`FVM.Memory.BodyWalk.elabSpecs`, the literal set's
  facts by {name}`FVM.Memory.BodyWalk.elabFacts`.
- Rules of the semantic monad: {name}`FVM.Memory.bw_start`, {name}`FVM.Memory.bw_bind`,
  {name}`FVM.Memory.bw_pure`, {name}`FVM.Memory.bw_throw`, {name}`FVM.Memory.bw_ite`,
  {name}`FVM.Memory.bw_ite_pos`, {name}`FVM.Memory.bw_ite_neg`, {name}`FVM.Memory.bw_dite`,
  {name}`FVM.Memory.bw_triple`, {name}`FVM.Memory.bw_meet`, {name}`FVM.Memory.bw_ofProp`.
- Rules of a block monad over it: {name}`FVM.Memory.bw_block_bind`,
  {name}`FVM.Memory.bw_block_pure`, {name}`FVM.Memory.bw_block_throw`,
  {name}`FVM.Memory.bw_block_lift`, and {name}`FVM.Memory.bw_toRun`, a block stated over its run.
- A block stated from its cut entry: {name}`FVM.Memory.BodyWalk.openEntry`, with the rules
  {name}`FVM.Memory.bw_pre_ex`, {name}`FVM.Memory.bw_pre_and`, {name}`FVM.Memory.bw_pre_ex_and`,
  {name}`FVM.Memory.bw_pre_and_r`.
- In the body view: {name}`FVM.Memory.LTriple.bodySpecAtLit` (the lists named), and a function of
  one block, {name}`FVM.Memory.LTriple.runBM_one_body`.

In more detail:

- A block may be stated from its entry in a cut map, its arguments free, rather than from the body's
  state. The walk first opens such an entry: its existentials become variables named after their
  binders, its conjuncts free of the state become hypotheses, and an equation of the arguments or of
  those variables is substituted, so that the walk meets the body's state over literal arguments.
  The blocks of a graph stated this way assemble into its local triple by a `match` on the label
  alone.
- Every rule is applied backward, once; the walk searches for nothing. A `let` is substituted, a
  bind stepped into, `pure` and `throw` end at the postcondition and the error assertion (in a block
  monad, a jump at the jump's assertion), a step of the semantic monad lifted into a block monad is
  walked in the semantic monad. An `if` is decided by the language's literal set or split; a `dite`
  splits; a `match` is reduced on constructors and literal reads, decided by the read set or the
  literal set, or split.
- A definition in the closed unfold set (`@[bwalk_unfold]`, the block monad's jump, and the names
  the language passes) is unfolded one step at a program's head, by delta or smart unfolding, so a
  definition by well-founded recursion is not unfolded, and its literal parts are reduced.
- Any other step takes the first specification that matches it, at reducible transparency: those
  given to the walk, in their order, then `@[bwalk_spec]`, then `@[lspec_pres]`, each table in its
  discrimination tree's order, a more general key first. A specification whose body's state does not
  fit the context is skipped, and so is one with a closed side condition that reduces to an equation
  between two different constructors, so that it is false. A step that no specification matches is
  rewritten once by the literal set and looked up again; then the walk stops with "no spec", listing
  each candidate and why it was skipped.
- On assertions, a meet splits, `∀` and `→` are introduced, `True` closes, a pure assertion becomes
  its proposition, and a body's state closes by assumption. Anything else is a verification
  condition, closed only by a `False` hypothesis or `rfl` on a closed equation, and tagged `vc1`,
  `vc2`, … in the walk's order.
- The tables' discrimination tree and the unfold set are cached per file, keyed on the tables'
  names and statements, the unfold set and the language's names.

Tests: `FVM.Tests.Core.Memory.BodyWalk` runs the walk at the Wasm instance through a test tactic:
the one-byte store and load proved local and stated in the body view's shape; a two-block program
of the block monad, each block walked, its local triple assembled by
{name FVM.Memory.LTriple.runBM_body}`LTriple.runBM_body` and shown to apply at a concrete store; a
general specification whose closed guard is false skipped for a specific one, and the "no spec"
message when no other is left; and a request's frame lemma on a concrete run.
`FVM.Tests.Core.Memory.BodyEntry` states the same two blocks from their entry in the cut map,
assembles them by a `match` on the label, shows the result applies at the same store, and opens an
entry with an existential and a pure conjunct.

{docstring FVM.Memory.BodyWalk.start}

{docstring FVM.Memory.BodyWalk.Config.make}

{docstring FVM.Memory.LTriple.bodySpecAtLit}
