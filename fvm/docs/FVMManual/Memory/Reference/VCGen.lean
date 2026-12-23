import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.VCGen`" =>
%%%
tag := "memory-layer-fvmmemoryvcgen"
%%%

The symbolic executor `lvcgen` ({ref "memory-layer-the-symbolic-executor"}[The symbolic
executor]), its attributes `@[lspec]`, `@[lvcgen_unfold]`, `@[lkeeps]` and `@[lspec_pres]`, its
options `lvcgen.skipClashing` and `lvcgen.elimNew`, and its rules.

- Rules: {name}`FVM.Memory.vc_hyp`, {name}`FVM.Memory.vc_hyp_rest`, {name}`FVM.Memory.vc_or`,
  {name}`FVM.Memory.vc_spec`, {name}`FVM.Memory.vc_spec_bind`, {name}`FVM.Memory.vc_pure_bind`,
  {name}`FVM.Memory.vc_bind_assoc`, {name}`FVM.Memory.vc_ite`, {name}`FVM.Memory.vc_dite`,
  {name}`FVM.Memory.vc_bind_ite`, {name}`FVM.Memory.vc_bind_dite`; `ExceptT.run` through a
  conditional, {name}`FVM.Memory.vc_run_ite`, {name}`FVM.Memory.vc_run_dite`.
- Raised errors: {name}`FVM.Memory.vc_throw`, {name}`FVM.Memory.vc_throw_bind`.
- Facts on the state kept across a step: {name}`FVM.Memory.vc_spec_keep`,
  {name}`FVM.Memory.vc_spec_bind_keep`.
- Plain triples: as a deterministic step, {name}`FVM.Memory.vc_det_wp`; under a guard,
  {name}`FVM.Memory.vc_guard_det`, {name}`FVM.Memory.LTriple.ofWPGuard`,
  {name}`FVM.Memory.LTriple.ofWPGuard_bind`; lifted, {name}`FVM.Memory.vc_pres`,
  {name}`FVM.Memory.vc_pres_bind`, {name}`FVM.Memory.vc_pres_bind_sp`,
  {name}`FVM.Memory.vc_triple_pre`.
- Loops, total: {name}`FVM.Memory.vc_iter_total`, {name}`FVM.Memory.vc_runBM_total`, and the forms
  with an assertion beside the invariant that `lvcgen` applies, {name}`FVM.Memory.vc_iter_total_fr`
  and {name}`FVM.Memory.vc_runBM_total_fr`; with a measure into a well-founded order,
  {name}`FVM.Memory.vc_iter_total_wf_fr` and {name}`FVM.Memory.vc_runBM_total_wf_fr`, for an
  entry {name FVM.Memory.VCGen.LoopSpec}`LoopSpec` with a proof of well-foundedness; with an
  invariant indexed by a ghost ({name}`FVM.GhostLoopInv`),
  {name}`FVM.Memory.vc_iter_total_ghost_fr`, {name}`FVM.Memory.vc_runBM_total_ghost_fr`,
  {name}`FVM.Memory.vc_iter_total_ghost_wf_fr` and {name}`FVM.Memory.vc_runBM_total_ghost_wf_fr`.
- The configuration of a run: {name}`FVM.Memory.VCGen.Config`, built by
  {name}`FVM.Memory.VCGen.Config.make`; the goal tags {name}`FVM.Memory.VCGen.Config.endTag`,
  {name}`FVM.Memory.VCGen.Config.stepTag`, and {name}`FVM.Memory.VCGen.uniqueTags`.

In more detail:

- A specification is generic in the error assertion and the divergence postcondition, which pass
  through unchanged.
- On the precondition, `lvcgen` also opens an existential, splits a disjunction, and closes a goal
  whose precondition is {name}`False`. The pure facts leave the precondition as they become
  hypotheses, so a step that keeps the precondition does not give them again; an equation among
  them is substituted, which removes a case split on a value read. On the program, it steps
  `pure a >>= f` to `f a`, reassociates a bind on the left of a bind, substitutes a `let` or `have`
  at the head (a `do` block's join point), rewrites `ExceptT.run` of a program of an exception layer
  to the program underneath, and ends at `pure a`. A split's new hypotheses are normalised, and a
  branch whose hypothesis becomes {name}`False` is closed.
- Each hypothesis is taken apart once, at the first elimination after it appears
  ({name FVM.Memory.VCGen.elimStep}`elimStep`), and the entailments skip it too: taking the whole
  context apart at every step costs a walk that has gathered many hypotheses at every step. A
  hypothesis whose type still holds a metavariable, such as an assertion left open, is looked at
  again once it may have taken a new shape. `set_option lvcgen.elimNew false in` takes the whole
  context apart at every step, as `sep_entail` on its own does.
- The whole call is `lvcgen [d₁, …] specs [h₁, …] invariants [step₁ => (I₁, m₁), …] using l₁, …`,
  every clause optional. `sep_entail` receives the definitions and lemmas given as `[d₁, …]` and
  `using l₁, …`, and the definitions tagged `@[lvcgen_unfold]`: a logic built on the local triple
  tags the assertion formers of its triples, so that every proof sees through them. A theorem or a
  local fact in `[d₁, …]` is a rewrite rule instead.
- For the head of a program, `lvcgen` tries the triples given in `specs [..]`, then, for `iter` and
  `runBM`, the loop rule, then the `@[lspec]` table, then the plain triples of `@[lspec_pres]`. Only
  applying a specification is backtracked; a loop rule is not, so a loop for which no invariant is
  left, or whose invariant the precondition does not give, is an error. A triple given in
  `specs [..]` or tagged `@[lspec]` whose program clashes with the step's, by a constructor or a
  literal of an argument, is skipped before unification (`lvcgen.skipClashing`); a numeral is
  compared only at {name}`Nat` and {name}`Int`, where two different numerals are two different
  values; `set_option lvcgen.skipClashing false in` turns the skip off. A plain triple is first
  matched against the step at reducible transparency.
- The plain triples of the step's head constant tagged `@[lspec_pres]` are tried one by one, and for
  each four routes in this order, the first that applies taken:
  1. a specification that names a smaller program, `Triple x (wp y Q E) Q E` at every `Q` and `E`:
     the walk goes on with `y` ({name FVM.Memory.LTriple.ofWP}`LTriple.ofWP`);
  2. a deterministic step that keeps the state, `Triple x (Q a) Q E` at every `Q` and `E`: the
     same, with the program `pure a`;
  3. a deterministic step that keeps the state, under a guard on the state,
     `Triple x ((fun _ s _ => G s) ⊓ Q a) Q E` at every `Q` and `E`: the guard is entailed from the
     precondition, then the same;
  4. the lift, whose side condition `MemPres` goes to `mem_pres`, and to the caller when `mem_pres`
     does not prove it.

  The first three need no `MemPres`. Before more program, the lift serves only a deterministic
  step, which may change the state: one whose precondition is its postcondition at one answer and
  one state; the rest of the program runs from its strongest postcondition. At the end of the
  program, the lift takes a plain triple of any shape.
- When a triple given in `specs [..]` and stated for the step fails there, and a guarded plain
  triple's guard does not follow from the precondition either, the walk tries the next plain triple,
  and reports the first failure when none is left, rather than leaving the guard as a goal.
- A triple given in `specs [..]` is elaborated once, its unassigned metavariables abstracted and
  opened afresh at every use, so a leading implicit argument takes a new value at each call. Its
  program's head may be a local, such as a function that the proof takes as a parameter.
- A keyed entry `step => (I, m)` of `invariants [..]` serves every loop whose step unifies with
  `step`, wherever the walk meets it, so a loop after an `if`, met once per branch, takes one entry.
  Entries may also be positional, `I, m`, taken in pairs by the loops in the order the walk first
  meets them, depth first, the `then` branch before the `else` branch; a loop met again in another
  branch takes its pair again, and keyed entries come first. At a loop, what holds must give the
  invariant at the first loop state, and the rest becomes an assertion beside it; the walk proves
  the step's triple like any program, and leaves the decrease as a goal when `sep_entail` does not
  prove it.
- An entry with a third component, `step => (I, m, hwf)` or positionally `(I, m, hwf)`, gives a
  measure into a type with a well-founded relation and the proof `hwf : WellFounded rel`, such as
  {name}`FVM.Measure.lexNat_wf`; the loop then goes through the well-founded rule, and its decrease
  is `rel (m s') (m s)`. Without the proof, a measure into another type than {name}`Nat` is not a
  measure of the `Nat` rules, and the walk stops at the loop.
- An entry `step => ghost I`, or positionally `ghost I`, gives an invariant `I x n` indexed by a
  ghost `n : Nat` and no measure; `ghost (I, hwf)` an index in the order of `hwf`. The loop goes
  through a ghost rule, whose precondition is `∃ n, I (.inl s₀) n` beside the rest: the entry's
  entailment chooses the index. Each back edge reaches `∃ n', n' < n ∧ I (.inl s') n'` (`rel n' n`
  with `hwf`), whose witness `sep_entail` fixes from the resources cancelled, then from the
  equations, before it proves the decrease; an exit gives `I (.inr t) n` at the round's index, and
  the loop's postcondition is `∃ n, I (.inr t) n`. The walk fixes the index by unification: in
  practice as the argument of an atom that `sep_entail` cancels, as in `cellPt l Perm.full n`, or as
  one side of an equation of the invariant, as in `∃ i, n = 10 - i ∧ … cellPt l Perm.full i`. An
  index under a function inside an atom, as in `cellPt l Perm.full (10 - n)`, is not found unless
  the cell holds a term of that form: at the loop's entry the walk then stops with the error that
  the precondition of the rule is not entailed, and leaves no goal for the index. At a back edge the
  walk goes on: a pure solver may fix the index at a value that a fact of the context happens to
  fit, as a bound `n' ≤ 10` of the invariant and the loop's guard `10 - n < 10` fix it at
  `(10 - n).succ`, and the walk leaves the atom's entailment and the decrease at that value, which
  can be false; when no fact fits, it leaves the existential as a goal. To have the walk find such
  an index, pin it by an equation of the invariant, as above, or let the cell hold the index itself.
  In the `invariants` clause, `ghost` is a keyword: a term whose first token is the identifier
  `ghost` is written in parentheses.
- A triple given in `specs [..]` may have parameters that its program does not fix, such as the
  callee's ghost `g'` of a contract assumed by
  {name FVM.Memory.LTriple.rec_total_ghost_wf}`LTriple.rec_total_ghost_wf`: the entailment of its
  precondition fixes them. When the walk substitutes an equation that eliminates a variable the type
  of a hypothesis given in `specs [..]` mentions, the hypothesis is reverted and introduced again
  under its name; the walk finds it by that name
  ({name FVM.Memory.VCGen.refreshSpec}`refreshSpec`), from the locals that
  {name FVM.Memory.VCGen.Config.make}`Config.make` records in the goal's context
  ({name FVM.Memory.VCGen.Config.specNames}`specNames`), so a language's own walk finds it too. A
  local of that name whose type has another shape (another number of binders, or another head
  constant after them) is an error.
- A keep lemma may have hypotheses: the walk proves them from what holds at the step, and does not
  use the lemma where it cannot.
- What `sep_entail` cannot prove at the end of the program, or in a specification's hypotheses, is
  left to the caller, as are the programs that no rule applies to.
- The assertion left open in a specification is a metavariable fixed before the program's state is
  introduced. An atom left for it that mentions that state is unfolded one step, which drops the
  state when the definition ignores it.
- The configuration is built once per run, with the normal form's simp context and the tables of
  `@[lspec]`, `@[lspec_pres]` and `@[lkeeps]` by head constant. A tactic built on `lvcgen` builds it
  with {name FVM.Memory.VCGen.Config.make}`Config.make`, then sets the goal tags: `endTag` names the
  goals left at the program's end after what the end is, `stepTag` the side conditions that a
  step's specification leaves after the step, and {name FVM.Memory.VCGen.uniqueTags}`uniqueTags`
  numbers the tags met twice, so that `case` reaches each goal.

Tests: `FVM.Tests.Core.Memory.VCGen` registers the test instance's store and load as `@[lspec]`
specifications, and proves with `lvcgen`: a store then a load beside another cell; a conditional on
the loaded value, and a precondition that never holds; two stores in a row; a swap of two cells, two
loads then two stores, also with the whole context taken apart at every step; a disjunctive and an
existential precondition; a dependent conditional, alone and before the rest of the program, and a
`match`; a request whose specification's precondition is not entailed, which `lvcgen` skips,
unfolds, and leaves to the caller; an atom that reads the state, left for the assertion that a
specification leaves open; a program stated with an assertion former tagged `@[lvcgen_unfold]`, and
a branch decided by a local fact; a fact on the state kept across two loads by keep lemmas, with and
without a hypothesis, and the controls: without the keep lemma, and without the fact that proves its
hypothesis; a join point and a program of an exception layer; a leaf that only `grind` proves, and
the same left when its budget is too small; leaves on which a solver reaches the recursion depth;
the goals tagged at the program's end and at a step; two specifications of one step function at two
commands, each step taking its own, and the cost the skip saves. `FVM.Tests.Core.Memory.ProgTotal`
runs `lvcgen` on loops, graphs, a recursive function, plain triples and a raised error, and
`FVM.Tests.Core.Memory.ProgTotalGhost` on loops, graphs and recursion with ghost measures
({ref "memory-layer-fvmmemoryprogtotal"}[reference]). `FVM.Tests.Core.Memory.VCGenBench` is a
benchmark: a loop whose rounds take eight steps stated as plain triples and eight stores, each
beside seven owned cells; its times are not gated.

{docstring FVM.Memory.vc_hyp_rest}

{docstring FVM.Memory.vc_spec_bind}

{docstring FVM.Memory.vc_spec_bind_keep}

{docstring FVM.Memory.vc_pure_bind}

{docstring FVM.Memory.vc_iter_total_fr}
