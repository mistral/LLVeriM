import VersoManual
import LLVM2LeanManual.Proofs.ProgramLogic
import LLVM2LeanManual.Proofs.Ownership
import LLVM2LeanManual.Proofs.Progress
import LLVM2LeanManual.Proofs.Refinement
import LLVM2LeanManual.Proofs.Kits
import LLVM2LeanManual.Proofs.Examples

open Verso.Genre Manual

#doc (Manual) "Proofs" =>
%%%
tag := "proofs"
%%%

This part is about proving properties of LLVM modules under the semantics of the previous part:
what one states about a function, the tools that prove it, and proofs carried to the end. Its six
chapters, in reading order:

- {ref "program-logic"}[The program logic] says what a property of a function is, a triple about a
  call of it over the whole state, and gives the lemmas `vcgen` needs, the block view, contracts and
  whole runs.
- {ref "ownership"}[Owned memory] proves such triples over the memory a function owns, with FVM's
  local triples and two walks, and brings the result back to a statement about the whole state.
- {ref "progress"}[Termination and progress] states the safety claims that rule out the undefined
  behaviour no single step shows, such as a `mustprogress` loop that spins, and the stack
  budgets.
- {ref "refinement"}[Refinement] relates two modules so that one may replace the other, and proves
  five optimisations.
- {ref "kits"}[The proof kits] are the tactics and lemmas that do a proof's recurring chores.
- {ref "examples"}[Worked examples] carries four proofs to the end: the contracts of two programs,
  the undefined behaviour of a run, and a GPU kernel's freedom from barrier divergence.

The first five chapters show statements and a few short proofs: each displayed theorem is an
`example` checked by the build, most by the library's theorem; a few definitions state a contract or
a cut map without proving it, and a few `#guard`s run a module. Worked examples shows whole proofs,
as the first page does ({ref "how-to-verify"}[How to verify a program with LLVM2Lean]), which the
manual's build elaborates.

Which tool fits a proof depends on what its claim quantifies over:

- _One run on concrete inputs._ That a call returns a given value, or reaches undefined behaviour,
  on given arguments is a claim about one run at one oracle, the answers to the run's open choices.
  The tactic `llvm_eval` proves it by running the semantics in Lean's kernel
  ({ref "how-to-verify-running-it"}[Running it]; {ref "kits"}[The proof kits]). One such run is
  enough to refute a safety claim, which holds at every oracle.
- _Every input, through a function's body._ A body is proved over owned memory, with `llvm_lvcgen`,
  FVM's symbolic executor, or `llvm_bwalk`, FVM's walk of a body as it is written; its triples speak
  only of the memory the body owns ({ref "ownership-local-triples"}[Local triples] sorts what
  crosses a call). The whole-state logic, `vcgen` with the program logic's
  lemmas and simplification set, is where a result is stated and used: contracts on the call,
  modifies clauses, whole runs. It can walk a body too, but then every call in it must restate what
  the call keeps; so a lifting lemma, which the tactic `llvm_from_native` picks, brings an
  owned-memory proof to the whole state instead, for a caller whose memory is well formed.
- _Every run ends, or keeps making progress._ A total contract gives the safety claim at once; a
  function that may run forever, such as a server, takes another route
  ({ref "progress"}[Termination and progress]).
- _One function in place of another._ Laws on instructions that lift to calls
  ({ref "refinement"}[Refinement]).

Each step of a proof over owned memory has its rule or tactic; the second recursion row is the
whole-state alternative:

:::table +header
*
  * step
  * rule or tactic
  * when
  * shown in
*
  * entry
  * `ltripleL_call_unrooted`
  * no argument needs a root
  * {ref "how-to-verify-the-proof"}[The proof]
*
  * entry
  * `ltripleL_call_of_body`
  * any entry, the body proved from the exact state that entering makes
  * {ref "examples-a-loop"}[A loop]
*
  * entry
  * `ltripleL_call_fn` with `ltripleL_enterFn`
  * the body started from an invariant of the proof's choosing
  * {ref "examples-an-array-in-memory"}[An array in memory]
*
  * a block
  * `llvm_lvcgen`, or `llvm_lvcs` to name its goals after the source
  * the default walk, which matches the owned parts at every step
  * {ref "ownership-the-walk"}[The walk]; {ref "examples-a-loop"}[A loop]
*
  * a block
  * `llvm_bwalk`, with `llvm_bentry`
  * a long body over many owned cells, where matching costs; the proof writes the atoms' positions
  * {ref "ownership-the-body-walk"}[The body walk]
*
  * the body
  * `LTriple.runBM_total`; `LTriple.runBM_body`
  * one lemma per block, with a cut map and a measure; the same in body mode, for blocks walked by
    `llvm_bwalk`
  * {ref "examples-a-loop"}[A loop]; {ref "ownership-the-body-walk"}[The body walk]
*
  * a call in the body
  * the callee's native contract, through `ltripleL_call_keep`
  * a callee proved apart
  * {ref "examples-a-call"}[A call]
*
  * the callee's `ret`
  * `ltripleL_popFrame_keptU`; `ltripleL_popFrame_kept`
  * a reader entered without roots; a reader entered with roots
  * {ref "ownership-calls-in-a-body"}[Calls in a body]
*
  * the callee's `ret`
  * `ltripleL_popFrame_keptG`; `ltripleL_popFrame_wr`
  * a writer; a reader that escapes a block, or a writer of a write set
  * {ref "ownership-calls-in-a-body"}[Calls in a body]
*
  * recursion
  * `ltripleL_call_rec_total_wf`; `ltripleL_call_rec`
  * a family of recursive functions over owned memory, total; partial
  * {ref "ownership-recursion-and-loop-invariants"}[Recursion and loop invariants]
*
  * recursion
  * `ProofKit.call_rec_rel`, or FVM's rules on the big step
  * a relational contract, or a triple, on the whole state
  * {ref "kits-proofkit"}[ProofKit]
*
  * recursion
  * a Lean induction on a measure, with `ltripleL_call_keep`
  * what the case studies `fact_rec` and `ackermann` do
  * {ref "examples-a-call"}[A call]
*
  * the whole state
  * `llvm_from_native`, by `triple_of_ltripleL`
  * a native contract lifted to a whole-state statement
  * {ref "ownership-back-to-whole-state-statements"}[Back to whole-state statements]
:::

{include 0 LLVM2LeanManual.Proofs.ProgramLogic}

{include 0 LLVM2LeanManual.Proofs.Ownership}

{include 0 LLVM2LeanManual.Proofs.Progress}

{include 0 LLVM2LeanManual.Proofs.Refinement}

{include 0 LLVM2LeanManual.Proofs.Kits}

{include 0 LLVM2LeanManual.Proofs.Examples}
