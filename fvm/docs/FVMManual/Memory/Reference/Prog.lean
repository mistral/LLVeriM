import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Prog`" =>
%%%
tag := "memory-layer-fvmmemoryprog"
%%%

The local triple, its rules, and the error kinds in triples
({ref "memory-layer-the-local-triple"}[The local triple],
{ref "memory-layer-loops-graphs-and-recursion"}[Loops, graphs and recursion],
{ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]). It imports
`FVM.Core.Memory.ProgBare` and `FVM.Core.Memory.ProgUnknown`.

- {name}`FVM.Memory.SAssn`, {name}`FVM.Memory.SEAssn`, {name}`FVM.Memory.LTriple`.
- Rules: {name}`FVM.Memory.LTriple.frame`, {name}`FVM.Memory.LTriple.bind`,
  {name}`FVM.Memory.LTriple.pure`, {name}`FVM.Memory.LTriple.throw`,
  {name}`FVM.Memory.LTriple.conseq`, {name FVM.Memory.LTriple.«exists»}`LTriple.exists`,
  {name}`FVM.Memory.LTriple.toTriple`, {name}`FVM.Memory.LTriple.ofPres`,
  {name}`FVM.Memory.LTriple.andTripleWf`, {name}`FVM.Memory.LTriple.andTriple`,
  {name}`FVM.Memory.LTriple.noErrWf`, {name}`FVM.Memory.LTriple.noErr`,
  {name}`FVM.Memory.LTriple.decode`, {name}`FVM.Memory.LTriple.emit`,
  {name}`FVM.Memory.LTriple.tryCatch`, {name}`FVM.Memory.LTriple.memOp`,
  {name}`FVM.Memory.LTriple.memOpF`, {name}`FVM.Memory.LTriple.ofSpec`,
  {name}`FVM.Memory.LTriple.toLTripleBare`.
- Helpers: {name}`FVM.Memory.LTriple.ret`, {name}`FVM.Memory.LTriple.of_false`,
  {name}`FVM.Memory.LTriple.pure_pre`, {name}`FVM.Memory.LTriple.pre`,
  {name}`FVM.Memory.LTriple.post`, {name}`FVM.Memory.LTriple.bind_ret`.
- Fixpoints: {name}`FVM.Memory.LTriple.iter_inv`, {name}`FVM.Memory.LTriple.iter`,
  {name}`FVM.Memory.always_adm_of_inv`, {name}`FVM.Memory.LTriple.runBM`,
  {name}`FVM.Memory.LTriple.rec`.
- Error kinds: {name}`FVM.Memory.kindQE`, {name}`FVM.Memory.kindQE_exhausted`,
  {name}`FVM.Memory.memOp_kindQE`, {name}`FVM.Memory.LTriple.memOpK`, {name}`FVM.Memory.no_ub`,
  {name}`FVM.Memory.no_ub_mem`.

The rules besides the frame rule, sequencing, returns, consequence, raised errors and existential
preconditions:

:::table +header
*
  * rule
  * for
  * what it asks
*
  * {name}`FVM.Memory.LTriple.memOp`
  * a request, from its guarded locality
  * a fact `Φ` on the state that gives the global guard
*
  * {name}`FVM.Memory.LTriple.memOpF`
  * a request, with a fact on the global part and a fact `F` on the other components
  * `MemIndep L F`, all that the fact on the other components needs
*
  * {name}`FVM.Memory.LTriple.ofSpec`
  * a request, from a specification that reads the state beyond the global part and the owned
    part
  * at every state, the full permission on the existing written items, and the response
*
  * {name}`FVM.Memory.LTriple.ofPres`
  * a step that leaves the memory alone, under any plain triple
  * `MemPres L x`
*
  * {name}`FVM.Memory.LTriple.andTripleWf`, {name}`FVM.Memory.LTriple.andTriple`
  * the facts of a plain triple on the state, with any error, added as pure conjuncts
  * the plain triple, which may assume the invariant for the first
*
  * {name}`FVM.Memory.LTriple.noErrWf`, {name}`FVM.Memory.LTriple.noErr`
  * any error assertion, for a run that raises no error where a fact on the state holds
  * a plain triple whose error assertion is `False`, which may assume the invariant for the first
*
  * {name}`FVM.Memory.LTriple.decode`, {name}`FVM.Memory.LTriple.emit`
  * an oracle read; an event
  * for an oracle read, counters outside the memory
*
  * {name}`FVM.Memory.LTriple.tryCatch`
  * an error handler
  * the guarded program's error assertion is the error handler's precondition
:::

A plain triple's facts join a local triple as pure conjuncts that claim no owned memory, though they
may read all of it through the lens ({name FVM.Memory.LTriple.andTripleWf}`andTripleWf`). That is
how a fact on the global part that a whole program keeps, but the memory model's rely does not,
crosses a call, in a rule for calls that a language built on the layer states.

A plain triple whose error assertion is `False` lets a local triple drop its own
({name FVM.Memory.LTriple.noErrWf}`noErrWf`, {name FVM.Memory.LTriple.noErr}`noErr`): a step that
cannot fail where a fact on the state holds then takes any error assertion. Both are provisional.

Only the rules for requests need the frame laws. The rules for loops, graphs and recursive functions
ask the divergence postcondition to be admissible only after the histories that the precondition or
invariant allows ({name FVM.Memory.LTriple.iter}`LTriple.iter` asks it after every history). So
{name}`FVM.DivPost.always` `G`, which asks `G` of every event
({ref "bases-four-divergence-postconditions"}[Four divergence postconditions]), meets the condition
when the invariant carries a history whose events meet `G`
({name FVM.Memory.always_adm_of_inv}`always_adm_of_inv`).

On error kinds:

- {name FVM.Memory.memOp_kindQE}`memOp_kindQE` gives the error premise of the rule of a request
  from `hκ`, from the hypothesis that every error that the guarded locality admits has an allowed
  error kind, and from `htrap`: every such error of error kind {name FVM.Memory.ErrKind.trap}`trap`
  meets `tp` where the precondition holds. {name FVM.Memory.LTriple.memOpK}`LTriple.memOpK` is
  that rule under {name FVM.Memory.kindQE}`kindQE`.
- Read as a plain triple ({name FVM.Memory.LTriple.toTriple}`LTriple.toTriple`), a triple under
  {name FVM.Memory.kindQE}`kindQE` has an outcome postcondition false on every error of error kind
  {name FVM.Memory.ErrKind.ub}`ub` or {name FVM.Memory.ErrKind.unsupported}`unsupported`. So it
  meets the side condition `hub` of {name}`FVM.SemM.triple_of_refines` for any class `U` of such
  errors, and, with the other side conditions, `hstart`, `hpost` and `heu`, carries along a
  refinement that reads only those errors as any behaviour. Whether `U` holds the errors of error
  kind {name FVM.Memory.ErrKind.unsupported}`unsupported` too is the language's choice.

Tests: `FVM.Tests.Core.Memory.Prog` proves, on the test instance: a trap after a store that keeps
the stored cell in its error assertion, also through an error handler; an oracle read, an event and
a loop, and a plain triple's facts joined to a local triple; trace safety through a loop; a value of
the global part named in an owned assertion; a load whose {name FVM.Memory.ErrKind.ub}`ub` the
precondition excludes; a recursive function and a control-flow graph; and a load whose
specification reads the state outside the memory, through
{name FVM.Memory.LTriple.ofSpec}`LTriple.ofSpec`. `FVM.Core.Memory.Integration` proves
({name}`FVM.Memory.alloc_then_use_guarded`), over any lawful memory model behind a lens that leaves
the oracle's counters outside the memory, a program that decodes an allocation from an oracle,
allocates and uses the new memory block, keeping an assertion beside it on return and on error, from
the two requests' guarded locality, when the allocation fails only as out of memory.

{docstring FVM.Memory.LTriple}

{docstring FVM.Memory.LTriple.frame}

{docstring FVM.Memory.LTriple.memOp}

{docstring FVM.Memory.LTriple.memOpF}

{docstring FVM.Memory.LTriple.ofSpec}

{docstring FVM.Memory.LTriple.andTripleWf}

{docstring FVM.Memory.LTriple.iter_inv}

{docstring FVM.Memory.LTriple.runBM}

{docstring FVM.Memory.LTriple.rec}

{docstring FVM.Memory.kindQE}

{docstring FVM.Memory.no_ub_mem}
