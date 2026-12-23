import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.ProgTotal`" =>
%%%
tag := "memory-layer-fvmmemoryprogtotal"
%%%

The total rules of the local triple ({ref "memory-layer-total-rules"}[Total rules]). It imports
`FVM.Core.Memory.Prog`.

- Loops: {name}`FVM.Memory.LTriple.iter_total`, {name}`FVM.Memory.LTriple.iter_total_ghost`.
- Control-flow graphs: {name}`FVM.Memory.LTriple.runBM_total`,
  {name}`FVM.Memory.LTriple.runBM_total_ghost`, {name}`FVM.Memory.LTriple.runBM_total_entry`; from
  blocks proved apart, {name}`FVM.Memory.LTriple.runBM_total_of`, with a block's postcondition
  {name}`FVM.Memory.blockPost` and its contract {name}`FVM.Memory.BlockTriple`; from an entry
  block that never jumps, {name}`FVM.Memory.LTriple.runBM_one`.
- Recursive functions: {name}`FVM.Memory.LTriple.rec_total`,
  {name}`FVM.Memory.LTriple.rec_total_ghostMeasure`; with contracts indexed by a ghost,
  {name}`FVM.Memory.LTriple.rec_total_ghost_wf`, {name}`FVM.Memory.LTriple.rec_total_ghost`.
- With a measure into a well-founded order: {name}`FVM.Memory.LTriple.iter_total_wf`,
  {name}`FVM.Memory.LTriple.iter_total_ghost_wf`, {name}`FVM.Memory.LTriple.runBM_total_wf`,
  {name}`FVM.Memory.LTriple.runBM_total_ghost_wf`, {name}`FVM.Memory.LTriple.runBM_total_entry_wf`;
  from an entry that gives the cut map at some index,
  {name}`FVM.Memory.LTriple.runBM_total_entry_ghost_wf`;
  {name}`FVM.Memory.LTriple.rec_total_wf`, {name}`FVM.Memory.LTriple.rec_total_ghostMeasure_wf`;
  blocks proved apart, {name}`FVM.Memory.LTriple.runBM_total_of_wf` with
  {name}`FVM.Memory.blockPostWF` and {name}`FVM.Memory.BlockTripleWF`.
- Blocks proved apart with a ghost index: {name}`FVM.Memory.LTriple.runBM_total_of_ghost_wf`,
  {name}`FVM.Memory.LTriple.runBM_total_of_ghost`, with {name}`FVM.Memory.blockPostG` and
  {name}`FVM.Memory.BlockTripleG`.
- Termination: {name}`FVM.Memory.LTriple.terminates`, a total local triple of a call read as a
  plain triple, then {name}`FVM.Terminates.of_triple`
  ({ref "effects-layer-proving-termination"}[Proving termination]).

In more detail:

- Every rule holds for any error assertion and any divergence postcondition, and needs no law of the
  memory model.
- Each rule with a measure has a well-founded form, suffix `_wf`, whose measure or index lives in a
  type `W` with a relation `rel` and the proof `hwf : WellFounded rel`, its first argument
  ({ref "logic-layer-well-founded-measures"}[Well-founded measures]). The rules with a {name}`Nat`
  measure are these forms at the order of {name}`Nat`, with the same statements;
  {name FVM.Memory.blockPost}`blockPost` is a definition of its own rather than
  {name FVM.Memory.blockPostWF}`blockPostWF` at the order of {name}`Nat`, and `lvcgen` unfolds it.
- {name FVM.Memory.BlockTripleG}`BlockTripleG` states a block at an index `n` of a cut map `I j n`,
  and its postcondition {name FVM.Memory.blockPostG}`blockPostG` a jump into the cut map at an index
  `n'` with `rel n' n`: the index is a ghost that the cut map ties to the state, so the measure may
  read what a jump does not carry, such as a counter kept in memory.
- The forms with a measure are the ghost forms at an index equal to the measure:
  {name FVM.Memory.LTriple.iter_total_wf}`iter_total_wf` is
  {name FVM.Memory.LTriple.iter_total_ghost_wf}`iter_total_ghost_wf` at the invariant
  `m s = n ∧ Inv s`, and {name FVM.Memory.LTriple.rec_total_wf}`rec_total_wf` is
  {name FVM.Memory.LTriple.rec_total_ghostMeasure_wf}`rec_total_ghostMeasure_wf` at `m c = n ∧ P c`.
  The graph rules are the loop rules on the loop of a graph's blocks ({name}`FVM.blockStep`).
- {name FVM.Memory.LTriple.iter_total_ghost_wf}`iter_total_ghost_wf` is the program-logic layer's
  ghost rule {name}`FVM.iter_total_ghost_wf` at each assertion `R` beside it.
  {name FVM.Memory.LTriple.rec_total_ghostMeasure_wf}`rec_total_ghostMeasure_wf` is
  {name FVM.Memory.LTriple.rec_total_ghost_wf}`rec_total_ghost_wf` with the index as both the ghost
  and the measure, and that rule is proved on the local triple itself: the contract it assumes for
  the calls inside must hold beside every assertion, not only beside the `R` of the outer call,
  while the program-logic layer's rule fixes, for all calls, the error postcondition, which
  holds `R`.
- {name FVM.Memory.LTriple.runBM_total_entry}`LTriple.runBM_total_entry` starts a graph from a
  precondition that gives the cut map at the entry jump, the form a function's body takes.
- {name FVM.Memory.LTriple.runBM_total_of}`LTriple.runBM_total_of` is
  {name FVM.Memory.LTriple.runBM_total}`LTriple.runBM_total` with the blocks' postcondition a
  definition, {name FVM.Memory.blockPost}`blockPost`, rather than a `match`, so that each block can
  be a lemma of its own, stated at {name FVM.Memory.BlockTriple}`BlockTriple` once its parameters
  are fixed: from the cut map at the block's jump, its label and arguments, to a jump into the cut
  map with the measure down, or a return in the graph's postcondition. With a lemma per block,
  `lvcgen` proves each on its own and sees through {name FVM.Memory.blockPost}`blockPost`.
- The recursive rules take the unfolding equation, `f.eq_1` for a definition by `partial_fixpoint`,
  where the partial rule takes the fixpoint induction principle. In
  {name FVM.Memory.LTriple.rec_total}`rec_total`, the assumed contract's precondition carries the
  decrease `m c' < m c`, which a call site proves next to the callee's precondition.
- {name FVM.Memory.LTriple.rec_total_ghost_wf}`rec_total_ghost_wf` states the program-logic
  layer's {name}`FVM.rec_total_ghost_wf` for the local triple and is proved on the local triple
  itself: the contract `P c g`, `Q c g` is indexed by
  the call and a ghost, the measure `μ c g` reads both, and the body assumes the contract at every
  call `c'` and ghost `g'` with `rel (μ c' g') (μ c g)`. The postcondition may read the ghost, which
  {name FVM.Memory.LTriple.rec_total_ghostMeasure_wf}`rec_total_ghostMeasure_wf`'s may not, and the
  callee's ghost `g'` may differ from the caller's.

Tests: `FVM.Tests.Core.Memory.ProgTotal` proves, on the toy language of
`FVM.Tests.Core.Memory.ProgUnknown`, the loops, graphs and recursive function at
{name FVM.DivPost.total}`DivPost.total`: a loop that stores its counter into an owned cell, by the
rule and through `lvcgen`, then followed by a store, and with a second cell beside it; a two-block
control-flow graph, by the rule, through `lvcgen`, from its blocks proved apart, from its returning
block alone, and with a second cell beside it that a store then writes; a loop after a conditional,
met once per branch, with a positional and with a keyed invariant, and a loop in each branch
followed by a third, keyed, with the control that a missing entry stops `lvcgen`; the countdown as a
recursive function, by the rule and through `lvcgen specs [ih]`; a specification given to `lvcgen`
with a leading implicit argument, used at two calls; and a program that ends by raising, with the
control that a wrong error assertion is left unproved. It also proves, for `FVM.Core.Memory.Pres`
and the plain triples of `lvcgen`, helpers that leave the memory alone, by `mem_pres` and by hand;
each route of a plain triple through `lvcgen`, each checked to use its own rule, with a negative
control; a guarded step, with and without its guard, and the failure of a triple given to `lvcgen`
reported in place of the guard; the tags of the goals each route leaves; a step that changes the
state, then a request that needs a fact of the memory at the new state; and the termination of a
call whose big step is the countdown's loop, from that loop's total local triple.
`FVM.Tests.Core.Memory.ProgTotalWF` proves, on the toy memory of `FVM.Tests.Core.Memory.VCGen`, a
loop with two phases whose inner counter is reset to a value that nothing bounds, total at the
lexicographic order on pairs ({name}`FVM.Measure.lexNat`): as a loop, by the rule and with a ghost
index; as a control-flow graph, from its block proved apart and by the rule with a `match`; as a
recursive function; and through `lvcgen` with `(I, m, hwf)`, keyed and positional, with the
control that without the proof the walk stops. It also proves a graph whose counter is kept in
memory, its block at {name FVM.Memory.BlockTripleG}`BlockTripleG`, and checks that the
{name}`Nat` rules are proved through the well-founded ones. `FVM.Tests.Core.Memory.ProgTotalGhost`
proves the termination examples with their counters in memory cells, the loops and graphs by
`lvcgen` with a ghost measure, and concludes each example's graph or recursion as termination at
every oracle by {name FVM.Memory.LTriple.terminates}`LTriple.terminates` (the counting loop also
under the error assertion for termination, by {name}`FVM.Memory.LTriple.terminatesTerm`): a
counting loop up to `10`, its index in the order of a counter that goes up; a loop bounded by a
choice, as a graph and as a loop, with the control that the plain form, whose measure on a jump
that carries nothing is a constant, does not close the proof; the two-phase loop, its index the pair
of cells at {name}`FVM.Measure.lexNat`; and a recursion on a choice whose callee's ghost is the cell
after the caller's store, by {name FVM.Memory.LTriple.rec_total_ghost_wf}`rec_total_ghost_wf` on
the big step. It also starts a ghost graph by
{name FVM.Memory.LTriple.runBM_total_entry_ghost_wf}`runBM_total_entry_ghost_wf`.

{docstring FVM.Memory.LTriple.iter_total_ghost}

{docstring FVM.Memory.LTriple.iter_total}

{docstring FVM.Memory.LTriple.runBM_total}

{docstring FVM.Memory.LTriple.rec_total}

{docstring FVM.Memory.LTriple.rec_total_ghost_wf}

{docstring FVM.Memory.LTriple.terminates}
