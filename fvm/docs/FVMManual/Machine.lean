import VersoManual
import FVM.Core
import Std.Tactic.Do
import FVMManual.Machine.Reference.Frame
import FVMManual.Machine.Reference.SmallStep
import FVMManual.Machine.Reference.Compress
import FVMManual.Machine.Reference.Transfer
import FVMManual.Machine.Reference.Morph
import FVMManual.Machine.Reference.Invariant
import FVMManual.Machine.Reference.InvariantLink
import FVMManual.Machine.Reference.View
import FVMManual.Machine.Reference.Stack
import FVMManual.Machine.Reference.StackLogic
import FVMManual.Machine.Reference.Bounded
import FVMManual.Machine.Reference.TimeTravel
import FVMManual.Machine.Reference.Contracts

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The machine layer" =>
%%%
tag := "machine-layer"
%%%

A language describes what one activation of a function does: how it starts, how it takes a step,
and how it goes on after a call ({ref "ideas-calls"}[Calls]). Calls then need a semantics, and two
needs pull it two ways. To run a program and watch its runs, the callers that wait for a result
should sit on an explicit stack, and each step should be small: then a step cannot hide a callee
that never returns, and a resource such as the stack can be counted. To prove a program, a call
should be one value, the callee's whole run, so that the callee's contract can stand in for its
code. Writing both semantics for each language, and proving that they agree, would mean redoing
that proof whenever the language changes.

The machine layer derives both from what the language gives: the _big step_, where a call is the
callee's whole run, and the _machine_, which keeps the suspended callers on a stack. It proves them
equal once, for every language, so a proof done on the big step holds of the machine. On that
equality it builds the ways to prove a function, says where a budget sits, and reads runs over a
monad that reports how they end.

:::table +header
*
  * part
  * what it gives
*
  * Frame semantics
  * the three primitives that a language gives, and three rules on them
*
  * The big step and the machine
  * the two semantics of calls, and their equality
*
  * Proving through the big step
  * contracts proved on the big step, by fixpoint induction, block by block, or one triple per
    primitive, and moved to the machine
*
  * Budgets
  * where a limit on a resource sits, and what relating a run under it to the unbounded run proves
*
  * Result views and the monad `SemB`
  * what a bounded check proves, and why a proof holds when a class of outcomes counts as any
    behaviour
:::

*The running example.* A function `down` calls itself on `n - 1` until `n` is `0`, and returns one
more than its callee's result, so a call of `n` returns `n`. It is defined with the primitives in
{ref "machine-layer-frames-and-primitives"}[Frames and primitives], and recurs in the machine's
stack, in a result computed from a prefix of the run, in a contract, and in a budget on frames. The
{ref "trace-layer"}[trace layer] gives it events.

```lean -show
namespace MachineLayer
set_option experimental.vcgen true
```

```lean
open Lean.Order Std.WP FVM
```

# Frame semantics
%%%
tag := "machine-layer-frame-semantics"
%%%

A language describes its functions by what one activation does; FVM does the rest.

## Frames and primitives
%%%
tag := "machine-layer-frames-and-primitives"
%%%

An activation's _frame_ is its state: where it is in the function's code, and the values it holds
({ref "ideas-calls"}[Calls]). A frame semantics {name}`FVM.FrameSem` `F : FrameSem m C Fr R` has
calls `C`, frames `Fr` and results `R`, in the language's monad `m`; in this chapter, `F` always
names a frame semantics. The types of its three primitives say what each returns:

```lean
variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m]
  {C Fr R : Type} (F : FrameSem m C Fr R)

example (c : C) : m Fr := F.init c
example (fr : Fr) : m (Fr ⊕ (R ⊕ (C × Fr))) := F.fstep fr
example (susp : Fr) (r : R) : m (Fr ⊕ R) := F.resume susp r
```

The `variable` line asks of `m` what the lower layers ask of a monad
({ref "background-what-each-layer-needs"}[What each layer needs]): the monad laws, an order on
computations in which chains have a supremum ({name Lean.Order.CCPO}`CCPO`), a bind that preserves
it ({name Lean.Order.MonoBind}`MonoBind`), and {name}`FVM.BindAdm`, which the equality of the two
semantics uses.

The control decision that {name FVM.FrameSem.fstep}`fstep` returns is `.inl fr'` to continue with
the frame `fr'`, `.inr (.inl r)` to return `r`, or `.inr (.inr (c, susp))` to request the call `c`
and leave the suspended frame `susp`. Given the callee's result, {name FVM.FrameSem.resume}`resume`
continues the suspended frame (`.inl fr`) or returns at once (`.inr r`). Returning at once suits
a frame whose call was its last action: it returns the callee's result, or a value made from it,
as `down` does below.

The monad carries every other effect: a state, exceptions, and the internal choices read from an
oracle ({ref "ideas-what-the-effects-and-choice-layers-add"}[What the effects and choice layers
add]), as the effects layer's monad does
({ref "effects-layer-the-semantic-monad"}[The semantic monad]). Nothing here mentions a stack: a
call is only a value that {name FVM.FrameSem.fstep}`fstep` returns, and FVM decides what happens to
it.

The running example `down` is a frame semantics over {name}`Option`, with calls, frames and
results in `Nat`. A frame is the activation's argument. The frame `0` returns `0`; any other frame
`n` requests the call of `n - 1` and is suspended as `n`; given the callee's result `r`, the
suspended frame returns `r + 1`:

```lean
/-- The running example: a call of `n` calls `n - 1`, down to `0`, and returns `n`. -/
def down : FrameSem Option Nat Nat Nat where
  init n := pure n
  fstep n := pure (if n = 0 then .inr (.inl 0) else .inr (.inr (n - 1, n)))
  resume _ r := pure (.inr (r + 1))
```

Notice that `down` is recursive, yet no primitive calls anything: the recursion is the call that
{name FVM.FrameSem.fstep}`fstep` requests.

## Three rules for a frame semantics
%%%
tag := "machine-layer-three-rules-for-a-frame-semantics"
%%%

Lean accepts any three functions of the right types, and the theorems of this chapter hold for all
of them.
Three rules make those theorems say what a language needs.

- *Rule 1: one frame semantics per setting.* A _setting_, such as a budget, is a parameter of the
  frame semantics, `sem : Setting → FrameSem m C Fr R`, not a value read from the monad. The
  budget theorems then compare a bounded and an unbounded frame semantics on the same calls
  ({ref "machine-layer-budgets-and-cuts"}[Budgets]). With the setting in a reader, they would
  compare one program at two reader values, and every contract would have to say which value it
  assumes.
- *Rule 2: primitives neither call nor loop.* They may use every effect of the monad, but a call
  is {name FVM.FrameSem.fstep}`fstep` returning `.inr (.inr (c, susp))`, and a loop is
  {name FVM.FrameSem.fstep}`fstep` continuing with `.inl`. So the recursion lives in FVM alone,
  which defines the big step once for every language
  ({ref "machine-layer-the-big-step-as-a-least-fixpoint"}[The big step as a least fixpoint]). Every
  activation goes through {name FVM.FrameSem.init}`init`, where a limit on frames can count it, and
  each step of the machine runs at most one primitive, so no step hides a run that never ends.
- *Rule 3: a block is entered only at its start, and a call resumes after itself.* The rule is for
  functions whose code is made of blocks
  ({ref "ideas-control-flow-graphs"}[Control-flow graphs]). A frame in the middle of a block is
  then reached only by moving forward in it, so what is left of the block shrinks at each step.
  Proofs that go block by block
  ({ref "machine-layer-path-compression-and-the-proof-pipeline"}[Path compression]) rest on this:
  FVM does the induction on what is left once, and a language proves one case per kind of step.

*Design.* Suppose instead that a call resumed at the call itself, with a flag saying that the call
is done. The resumed frame would have as much of the block left as the frame that made the call, so
what is left would not shrink across the call. And after a call at the start of a block, the
resumed frame would sit where a frame that enters the block sits, so a proof that tells block
entries from the middle of blocks would take it for an entry. Resuming after the call moves the
frame one step on in its code: inside the block, with less of it left. (In a language whose blocks
are lists of instructions, for instance, a block is entered at its first instruction, and a call
resumes at the next one.)

# The big step and the machine
%%%
tag := "machine-layer-the-big-step-and-the-machine"
%%%

From the three primitives, FVM derives two semantics of calls and proves them equal.

## The big step as a least fixpoint
%%%
tag := "machine-layer-the-big-step-as-a-least-fixpoint"
%%%

The big step runs one activation. It sets up the callee's frame, then runs the _frame loop_, which
repeats {name FVM.FrameSem.fstep}`fstep`. At each control decision it continues with the new frame,
returns the result, or, at a call, runs the callee's whole run and resumes the suspended frame
with its result. One round of the frame loop is the _big-step frame step_ {name}`FVM.bigStep`,
given a meaning `call : C → m R` of calls, and the frame loop is {name}`FVM.iter` of it. The
big-step call {name}`FVM.callBig` takes itself as the meaning of calls:

```lean
example (c : C) : callBig F c = (F.init c >>= iter (bigStep F (callBig F))) :=
  callBig_unfold F c
```

It appears in its own definition, so Lean defines it with the keyword `partial_fixpoint`, which
gives a recursive definition the least solution of its equation
({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]). A function that calls
itself forever is then a divergence, the bottom over {name}`Option`. The keyword needs a proof
that the body preserves the order. The recursive call occurs only inside
{name}`FVM.bigStep`, under {name}`FVM.iter`, so two lemmas give it for every frame semantics: one
about {name}`FVM.bigStep`, and the base layer's about {name}`FVM.iter`.

Properties of the big step are proved by {ref "background-fixpoint-induction"}[fixpoint induction].
Here `P` is a property of meanings of calls `C → m R`, not a precondition, and an unfolding is one
activation, with an arbitrary approximation `X` as the meaning of calls:

```lean
example (P : (C → m R) → Prop) (hadm : admissible P)
    (h : ∀ X, P X → P (fun c => F.init c >>= iter (bigStep F X))) : P (callBig F) :=
  callBig_induct F P hadm h
```

Its variant {name}`FVM.callBig_induct_le` also gives the induction step the bound
`X ⊑ callBig F`. A fact already proved of the big step at some call then holds of `X` at that
call, if a less defined computation keeps it: an activation can use it at a call that the property
being proved says nothing about.

*Design.* A relation between a call and its result would not run or rewrite, and would need a
second relation for divergence. As a function into the monad, the big step rewrites by its
unfolding, and one equation covers results, exceptions and divergence.

## The machine
%%%
tag := "machine-layer-the-machine"
%%%

The machine runs the same calls with an explicit stack. A _configuration_ {name}`FVM.MState` is one
of `call c st` (about to set up the callee of `c`), `exec fr st` (running the frame `fr`) or
`ret r st` (a frame has returned `r`), above a _stack_ `st` of suspended frames, innermost first.
One machine step, {name}`FVM.mstep`, runs at most one primitive and rearranges the stack:

- from `call c st`, {name FVM.FrameSem.init}`init` gives a frame `fr`, and the machine goes to
  `exec fr st`;
- from `exec fr st`, {name FVM.FrameSem.fstep}`fstep` continues (`exec fr' st`), returns
  (`ret r st`), or requests a call: the machine pushes the suspended frame and goes to
  `call c (susp :: st)`;
- from `ret r (susp :: st)`, it pops `susp` and runs {name FVM.FrameSem.resume}`resume`;
- `ret r []` ends the run with `r`.

The machine {name}`FVM.runM` repeats the step with {name}`FVM.iter`. That loop is its only
recursion, and a tail recursion: the stack is data.

```lean
example : runM F = iter (mstep F) := rfl

example (r : R) : mstep F (.ret r []) = pure (.inr r) := mstep_ret_nil F r
```

The _depth_ of a configuration, {name}`FVM.MState.depth`, counts its frames: the suspended ones,
plus the one that runs or is being set up. A step changes it by at most one.

For `down`, the machine from `call 2 []` goes through `exec 2 []`, `call 1 [2]`, `exec 1 [2]`,
`call 0 [1, 2]`, `exec 0 [1, 2]`, `ret 0 [1, 2]`, `ret 1 [2]` and `ret 2 []`, and ends with `2`.
Each call pushes the caller's suspended frame, so the depth rises to 3 at `call 0 [1, 2]`; each
return to a caller pops its suspended frame, whose {name FVM.FrameSem.resume}`resume` adds one to
the result on the way out.
Notice that each step runs at most one primitive: from `call 1 [2]` to `exec 1 [2]`, for
instance, only {name FVM.FrameSem.init}`init`.

## Small steps
%%%
tag := "machine-layer-small-steps"
%%%

{name}`FVM.stepN` gives the configuration after `n` machine steps, or the result if the run ended
before. It recurses on `n`, with no fixpoint, so Lean evaluates it wherever the primitives
evaluate. The run is `n` steps followed by the run from where they stopped, where `kont X`
({name}`FVM.kont`) continues with `X s'` on `.inl s'` and returns `r` on `.inr r`. So a prefix that
has finished gives the run's result, and, by the equality of the next section, the big step's. The
second statement asks the prefix to have ended in every branch, as `Sum.inr <$> y` for a
computation `y` of the result:

```lean
example (n : Nat) (s : MState C Fr R) : runM F s = (stepN F n s >>= kont (runM F)) :=
  runM_eq_stepN F n s

example (n : Nat) (c : C) (y : m R) (h : stepN F n (.call c []) = Sum.inr <$> y) :
    callBig F c = y :=
  callBig_of_stepN_inr F n c y h
```

For `down`, four steps from `call 2 []` reach the call of `down 0`, above two suspended frames,
and nine steps finish the run. The second fact, checked by evaluation, gives the big step's result:

```lean
example : stepN down 4 (.call 2 []) = some (.inl (.call 0 [1, 2])) := rfl

example : callBig down 2 = some 2 := callBig_of_stepN_inr down 9 2 (some 2) rfl
```

A prefix of `n` steps, with "not finished" read as the bottom, is the unrolling {name}`FVM.iterFuel`
of the iteration layer ({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with
fuel]), so the {ref "machine-layer-bounded-checks"}[bounded checks] apply to machine prefixes.

## Why the machine equals the big step
%%%
tag := "machine-layer-why-the-machine-equals-the-big-step"
%%%

The two semantics agree from every configuration, divergence and exceptions included. For that,
the big step gives a configuration a meaning, {name}`FVM.denM`: run the current activation by the
big step, then the stack. A stack means: resume the innermost frame with the result, finish its
activation, and pass its result outwards. The main theorem of the layer, and its case for a whole
program:

```lean
example : runM F = denM F := runM_eq_denM F

example (c : C) : runM F (.call c []) = callBig F c := runM_call_nil F c
```

Both sides are least fixpoints, so the proof shows each below the other.

- _Machine below big step._ One machine step followed by the big-step meaning is that meaning,
  checked by one unfolding per kind of configuration. The machine is the least solution of that
  equation, so it is below the big-step meaning.
- _Big step below machine._ Two nested fixpoint inductions, on {name}`FVM.callBig` and on the frame
  loop, show that each approximation of the big step, followed by the machine's continuation for a
  stack, is below the machine at that stack; an induction on the stack ends the proof. The
  continuation for a stack `st` is `resumeM F st` ({name}`FVM.resumeM`), the machine started on a
  result above `st`. For an approximation `X`, the outer property reads
  `∀ c st, X c >>= resumeM F st ⊑ runM F (.call c st)`, and the inner one is the same for a
  running frame. At a call the machine has just pushed a frame, so the property must hold at every
  stack. Its form, `x >>= k ⊑ y`, is admissible in `x` by {name}`FVM.BindAdm`
  ({ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a monad]).

Neither half counts steps, so no measure has to match machine steps with unfoldings.

*Design.* Defining the big step as the machine on an empty stack would make the equality hold by
definition, but would leave the big step without an unfolding that shows one activation, which
contracts need. Here the machine's stack is the big step's continuation, "run the callee, then
resume", stored as data.

# Proving through the big step
%%%
tag := "machine-layer-proving-through-the-big-step"
%%%

Proofs work on the big step, where one unfolding shows a whole activation and a call is one value.

## Contracts on the big step
%%%
tag := "machine-layer-contracts-on-the-big-step"
%%%

A contract of a function is a triple for every call
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]). It is
proved by fixpoint induction on the big step: assume the contract of every call for an
approximation `X`, and prove it for one activation that uses `X` as the meaning of calls. The
induction hypothesis gives the callees' contracts, so the proof of a caller never unfolds a
callee. The contract then holds on the machine started on the call ({name}`FVM.transfer_nil`):

```lean
variable {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

example (c : C) {P : Pred} {Q : R → Pred} {E : EPred} (h : ⦃ P ⦄ callBig F c ⦃ Q; E ⦄) :
    ⦃ P ⦄ runM F (.call c []) ⦃ Q; E ⦄ :=
  transfer_nil F c h
```

The transfer is a rewrite by the equality of the two semantics, so it holds for every triple,
partial or total. Above a stack `st` of suspended frames, the callee's contract is combined with a
contract of what the stack does with the result, the machine's continuation `resumeM F st`
({ref "machine-layer-fvmmachinetransfer"}[`FVM.Core.Machine.Transfer`] lists the forms).

The induction is that of {ref "logic-layer-contracts-of-recursive-functions"}[Contracts of
recursive functions], applied to the big step. FVM proves the big step's fixpoint induction and its
unfolding equation once, and so states the logic layer's five recursion rules for the big step of
every frame semantics ({ref "machine-layer-fvmmachinecontracts"}[`FVM.Core.Machine.Contracts`]):

- _partial_: a run that never ends meets the contract, which needs the exception postcondition `E`
  to accept divergence from each precondition, the side condition `divOK` of
  {name}`FVM.PartialWP` ({ref "logic-layer-admissible-triples"}[Admissible triples]);
- _partial with a ghost_: the same, with the contract indexed by a value that the proof uses and
  the program does not;
- _total_: with a measure on calls that decreases at each call, a natural number or a value in a
  well-founded order ({ref "logic-layer-well-founded-measures"}[Well-founded measures]);
- _total with a ghost_: the same for contracts indexed by a ghost, with a measure on the call and
  the ghost, which may read the state that the ghost names;
- _total with a measure that reads the state_: a measure on calls read from the state at each
  call, such as a counter in memory that bounds the recursion
  ({ref "logic-layer-a-measure-in-the-state"}[A measure in the state]).

In the partial rules, the step of the induction is one activation,
`F.init c >>= iter (bigStep F X)`, with the meaning of calls `X` assumed to meet the contract; in
the total rules, `X` is `callBig F`, assumed to meet it at calls of smaller measure, or at calls
and ghosts of smaller measure in the rule with a ghost. The partial
rule, {name}`FVM.callBig_rec_partial`:

```lean
example {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] (P : C → Pred)
    (Q : C → R → Pred) (E : EPred) (hdiv : ∀ c, divOK (P c) E)
    (hact : ∀ X : C → m R, (∀ c, ⦃ P c ⦄ X c ⦃ Q c; E ⦄) →
      ∀ c, ⦃ P c ⦄ (F.init c >>= iter (bigStep F X)) ⦃ Q c; E ⦄) :
    ∀ c, ⦃ P c ⦄ callBig F c ⦃ Q c; E ⦄ :=
  callBig_rec_partial F P Q hdiv hact
```

For `down`, the contract "a call of `n` returns `n`" follows from the total rule, with `n` as the
measure: an activation of `n` other than `0` calls `n - 1`, of smaller measure, whose contract gives
`n - 1`, and returns one more.

These rules prove the activation's loop as it is, one frame's step at a time. The proof pipeline of
the next two sections does the same induction at the granularity of blocks.

*Design.* Contracts, and the goals of the tactic `vcgen`
({ref "background-generating-verification-conditions"}[Generating verification conditions]), are
stated on the big step. On the machine, the same proof would need an invariant of every stack.

## Path compression and the proof pipeline
%%%
tag := "machine-layer-path-compression-and-the-proof-pipeline"
%%%

The frame loop has a state wherever {name FVM.FrameSem.fstep}`fstep` stops, and by rule 2 it stops
at every call, often in the middle of a block. The Floyd rules
({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]) need an assertion at every state
of the loop, while a proof wants them only at block entries, its cut points
({ref "iteration-layer-path-compression"}[Path compression]). So a language also gives a _block
step_, which runs the rest of a block to its end, with its calls inline as the callees' meanings.
The _block loop_ repeats it.

Path compression relates the two loops. A test `Mid : Fr → Bool` picks the frames in the middle of
a block, and the step compressed past them, `comp Mid step` ({name}`FVM.comp`), keeps stepping
while the next state is such a frame. A language proves its _compression equation_: for every
meaning of calls, its big-step frame step compressed past `Mid` is its block step. By rule 3,
{name}`FVM.comp_eq_of_step` reduces that to one case per kind of step
({ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to end]). Then the big
step is the block loop:

```lean
example (Mid : Fr → Bool) (block : (C → m R) → Fr → m (Fr ⊕ R))
    (h : ∀ call, comp Mid (bigStep F call) = block call) (c : C) :
    callBig F c = (F.init c >>= iter (block (callBig F))) :=
  callBig_block F Mid block h c
```

The proof of a function then has four steps, which the next section walks through:

1. fixpoint induction on the big step at block granularity ({name}`FVM.callBig_induct_block`),
   with the contract as the property;
2. unfold one activation to its blocks, by the compression equation;
3. prove the block loop with a Floyd rule and `vcgen`, the induction hypothesis giving the callees'
   contracts;
4. move the contract to the machine with {name}`FVM.transfer_nil`.

*Design.* {name FVM.FrameSem.fstep}`fstep` does not run a whole block, since its calls would then
run inside a primitive, against rule 2. The machine needs a step that stops at calls, and a proof
wants one that runs through them; compression shows that they are one semantics.

## The proof pipeline, end to end
%%%
tag := "machine-layer-the-proof-pipeline-end-to-end"
%%%

This section walks the four steps on arbitrary parameters. On the way, it joins the two ways FVM
runs a control-flow graph: blocks in the block monad, whose jumps are exceptions, run as one loop
({ref "ideas-control-flow-graphs"}[Control-flow graphs]); and the block step of a frame semantics,
reached by the compression equation.

Take a frame semantics whose frames are pairs `(l, args)` of a label and arguments, which
together say where an activation is in its code and what values it holds. A frame at the entry
of a block is then a jump target. The language writes its blocks in the block monad
`BM Label Args m`, in which a jump is an exception carrying its target. For a meaning
`X : C → m R` of calls, `blocks X j` runs the code from the frame `j` to the end of its block,
runs each call `c` as `X c`, and ends with a jump or a return. {name}`FVM.blockStep` reads such a
run as one step of the block loop, which continues at the target of a jump or ends with the return;
{name}`FVM.runBM` repeats it. `Mid` picks the frames in the middle of a block:

```lean -show
section Pipeline
```

```lean
variable {Label Args : Type} (F : FrameSem m C (Label × Args) R) (Mid : Label × Args → Bool)
  (blocks : (C → m R) → Label × Args → BM Label Args m R)
  {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK]
```

*The compression equation.* The language gives a _rank_ `rank : Label × Args → Nat`, how much of
its block a frame has left. {name}`FVM.comp_eq_of_step` does the induction on the rank itself, so
the language proves one big-step frame step at a time. After the step from a frame `j`, the
continuation `compK Mid K` ({name}`FVM.compK`) goes on with `K` at a mid-block frame and stops at
any other. The proof may assume, as its induction hypothesis, that `K` is the block step at every
mid-block frame of smaller rank, and shows that the result is the block step at `j`. By rule 3, it
has one case per kind of step: a step inside the block, which lowers the rank, a call, a jump and a
return.

```lean
example (rank : Label × Args → Nat) (X : C → m R)
    (h : ∀ j (K : Label × Args → m ((Label × Args) ⊕ R)),
      (∀ j', Mid j' = true → rank j' < rank j → K j' = blockStep (blocks X j')) →
      (bigStep F X j >>= compK Mid K) = blockStep (blocks X j)) :
    comp Mid (bigStep F X) = fun j => blockStep (blocks X j) :=
  comp_eq_of_step Mid _ _ rank h
```

The two ways of running a graph then meet. An activation sets up its frame, then runs its blocks
as a graph, with the big step as the meaning of calls:

```lean
example (hcomp : ∀ X, comp Mid (bigStep F X) = fun j => blockStep (blocks X j)) (c : C) :
    callBig F c = (F.init c >>= runBM (blocks (callBig F))) :=
  callBig_block F Mid _ hcomp c
```

*Steps 1 and 2: fixpoint induction, at block granularity.* The contract gives a precondition
`P c` and a postcondition `Q c` for every call `c`, with one exception postcondition `E`. As a
property of a meaning of calls, it is admissible when `E` accepts divergence from every `P c`, the
side condition `divOK` of {ref "logic-layer-admissible-triples"}[Admissible triples], so fixpoint
induction on the big step proves it. By the compression equation, the induction step is one
activation written with the blocks: for any meaning `X` that meets the contract, setting up the
frame and running the blocks with `X` meets it too.

```lean
example (hcomp : ∀ X, comp Mid (bigStep F X) = fun j => blockStep (blocks X j))
    (P : C → Pred) (Q : C → R → Pred) (E : EPred) (hdiv : ∀ c, divOK (P c) E)
    (hact : ∀ X : C → m R, (∀ c, ⦃ P c ⦄ X c ⦃ Q c; E ⦄) →
      ∀ c, ⦃ P c ⦄ (F.init c >>= runBM (blocks X)) ⦃ Q c; E ⦄) :
    ∀ c, ⦃ P c ⦄ callBig F c ⦃ Q c; E ⦄ :=
  callBig_induct_block F Mid _ hcomp _ (admissible_triple_fun P Q E hdiv) hact
```

*Step 3: one activation, one block at a time.* The proof gives a cut map `I`, an assertion at
every block entry. The frame that {name FVM.FrameSem.init}`init` sets up must meet it, `E` must
accept divergence wherever it holds (`divOK (I j) E`), and each block, entered where it holds,
must return in `Q c` and jump only where it holds. The Floyd rule for graphs,
{name}`FVM.runBM_partial`, then proves the graph; the cut map is the invariant of the block loop.

```lean
example (X : C → m R) (c : C) (P : C → Pred) (Q : C → R → Pred) (E : EPred)
    (I : Label × Args → Pred) (hinit : ⦃ P c ⦄ F.init c ⦃ I; E ⦄) (hdiv : ∀ j, divOK (I j) E)
    (hblocks : ∀ j, ⦃ I j ⦄ blocks X j ⦃ Q c; (I, E) ⦄) :
    ⦃ P c ⦄ (F.init c >>= runBM (blocks X)) ⦃ Q c; E ⦄ :=
  Triple.bind _ _ _ hinit (runBM_partial I hdiv hblocks)
```

`vcgen` proves the triple of each block. Jumps are exceptions, so it stops at every jump with
the cut map at the target ({ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]). At
every call it applies the contract of `X`, the induction hypothesis, without unfolding the callee.
Take a block that runs the call `X (g j)`, then jumps or returns by a test `b` of the result.
`vcgen` leaves four conditions, in this order: the callee's precondition; `E ⊑ E` for the
callee's exceptions, which the block passes on; the jump; and the return.

```lean
example (X : C → m R) (P : C → Pred) (Q : C → R → Pred) (E : EPred)
    (hX : ∀ c, ⦃ P c ⦄ X c ⦃ Q c; E ⦄) (c : C) (I : Label × Args → Pred) (j : Label × Args)
    (g : Label × Args → C) (b : R → Bool) (l : R → Label) (args : R → Args) (ret : R → R)
    (hcall : I j ⊑ P (g j)) (hjump : ∀ r, b r → Q (g j) r ⊑ I (l r, args r))
    (hret : ∀ r, ¬ b r → Q (g j) r ⊑ Q c (ret r)) :
    ⦃ I j ⦄ (liftM (X (g j)) >>= fun r => if b r then jump (l r) (args r) else pure (ret r) :
      BM Label Args m R) ⦃ Q c; (I, E) ⦄ := by
  vcgen [hX]
  all_goals solve_by_elim [PartialOrder.rel_refl]
```

*Step 4: the machine.* {name}`FVM.transfer_nil` moves the contract to the machine started on the
call. Chained, the four steps prove the contract on the machine from three facts about the
language's code: the compression equation, the cut map at the frame that
{name FVM.FrameSem.init}`init` sets up, and the triple of each block given the callees'
contracts. Two side conditions on the assertions complete them: `E` accepts divergence from every
`P c` and every `I c j`. Notice that the cut map is now indexed by the call, `I c`: its assertions
may mention the call's arguments, though the frames do not hold them.

```lean
example (hcomp : ∀ X, comp Mid (bigStep F X) = fun j => blockStep (blocks X j))
    (P : C → Pred) (Q : C → R → Pred) (E : EPred) (I : C → Label × Args → Pred)
    (hdivP : ∀ c, divOK (P c) E) (hdivI : ∀ c j, divOK (I c j) E)
    (hinit : ∀ c, ⦃ P c ⦄ F.init c ⦃ I c; E ⦄)
    (hblocks : ∀ X : C → m R, (∀ c, ⦃ P c ⦄ X c ⦃ Q c; E ⦄) →
      ∀ c j, ⦃ I c j ⦄ blocks X j ⦃ Q c; (I c, E) ⦄)
    (c : C) : ⦃ P c ⦄ runM F (.call c []) ⦃ Q c; E ⦄ := by
  apply transfer_nil -- step 4
  revert c
  refine callBig_induct_block F Mid _ hcomp _ (admissible_triple_fun P Q E hdivP)
    fun X hX c => ?_ -- steps 1 and 2
  exact Triple.bind _ _ _ (hinit c) (runBM_partial (I c) (hdivI c) (hblocks X hX c)) -- step 3
```

```lean -show
end Pipeline
```

For total correctness the chain is the same, with the total rules of the program-logic layer. The
equation between the two ways of running a graph is the unfolding equation that the total rule of
{ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions] asks for,
and the total rule of {ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions] proves the
graph.

## Frame invariants
%%%
tag := "machine-layer-frame-invariants"
%%%

A property of every run, such as "no run stops with a given error", is proved one primitive at a
time, as a _frame invariant_ {name}`FVM.FrameInv`. It fixes one exception postcondition `E` that
every run must meet. Its assertions are indexed by a _ghost_ `g : G`, a value that the proof uses
and the program does not, fixed for one activation. It gives four of them, and the ghost of each
callee:

- `pre g c` holds when the call `c` is set up, and `post g c r` when its activation returns `r`;
- `frame g c fr` holds of each running frame `fr` of that activation;
- `susp g c s c'` is a pure fact, which does not read the state, about a frame `s` suspended on a
  call `c'`;
- `callee g c s c'` is the ghost at which the callee `c'` of that suspended frame starts. It is
  computed from the caller's ghost, the call and the suspended frame, without reading the state.

The obligations are one triple per primitive, and two side conditions:

- {name FVM.FrameSem.init}`init` goes from `pre` to `frame`;
- {name FVM.FrameSem.fstep}`fstep` goes from `frame` to `frame`, to `post`, or, at a call, to the
  suspended frame's fact and the callee's `pre` at the callee's ghost;
- {name FVM.FrameSem.resume}`resume` goes from the callee's `post`, at the same ghost, back to
  `frame` or `post`;
- `E` accepts divergence from `pre` and from `frame` states, the side condition `divOK` of the
  partial rules.

FVM then proves the contract of every call, on the big step and on the machine:

```lean
example {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] {G : Type} {E : EPred}
    (I : FrameInv divOK G F E) (g : G) (c : C) :
    ⦃ I.pre g c ⦄ runM F (.call c []) ⦃ I.post g c; E ⦄ :=
  I.runM_call_nil g c
```

With an `E` that rejects a class of outcomes, the theorem reads: if no primitive raises one from an
invariant state, no run does. For "no run raises the outcome `e`", every assertion can hold
everywhere and `E` reject `e`: the obligations then say that no primitive raises `e`, from any
state. A stronger invariant adds what the primitives need to know, such as a fact about every
frame.

A frame invariant and the proof pipeline answer different needs. The obligations of a frame
invariant are about the three primitives, not about the code of any function, so one proof covers
every run of the language: it suits a property that every function has. The pipeline proves a
contract of particular functions from their code: it suits what a function computes.

*Design.* A suspended frame keeps a pure fact, not an assertion on the state, because the callee
runs in between and may change the state. The ghost lets `post` relate the state at the end of a
call to the state at its start: with `g` the value of some part of the state when the call is
set up, `post g c r` can say that the call gives that part back unchanged. Since `callee` does not
read the state, this needs the caller's ghost and its suspended frame to determine that value at
each call it makes. Take `G := Unit` when nothing needs relating.

## Linked ghosts
%%%
tag := "machine-layer-linked-ghosts"
%%%

A contract that a call gives back part of the state as it found it is stated most directly with the
state at the call's start as the ghost: a _snapshot_. A frame invariant cannot take one. The
callee's ghost is computed from the caller's ghost, its call and its suspended frame, without
reading the state, and the state at the callee's start is no function of those.

A _frame invariant with linked ghosts_ ({name}`FVM.FrameInvLink`) replaces the function
{name FVM.FrameInv.callee}`callee` by a relation, the link `link g c s c' g'`, between the caller's
ghost `g` and the callee's ghost `g'`. Its obligations at a call and at a return change accordingly:

- at a call, {name FVM.FrameSem.fstep}`fstep` promises that there is a ghost `g'` linked to the
  suspended frame at which the callee's `pre g' c'` holds, an existential over ghosts, written as a
  supremum in the lattice of assertions;
- {name FVM.FrameSem.resume}`resume` receives the callee's `post g' c' r` at that same `g'`, and the
  link as a pure fact.

So the proof of {name FVM.FrameSem.fstep}`fstep` chooses the callee's ghost, and may choose the
state at the call. The link records what the caller needs to know of that state, such as "it is the
stack I started with, with one more entry on top", as a pure fact. When the callee's `post` then
says how the state at the return relates to `g'`, the caller combines the two. FVM proves the
contract of every call as for a frame invariant:

```lean
example {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] {G : Type} {E : EPred}
    (I : FrameInvLink divOK G F E) (g : G) (c : C) :
    ⦃ I.pre g c ⦄ callBig F c ⦃ I.post g c; E ⦄ :=
  I.callBig g c
```

*Design.* The link adds convenience, not power. A frame invariant is the case of a functional
link, the suspended frame's fact together with `g' = callee g c s c'`. Conversely, a frame
invariant with linked ghosts is a frame invariant whose ghost is a set of ghosts, the callee's set
being the ghosts linked to a member of the caller's; an assertion holds at a set when it holds at
some member. The two give the same contracts, provided `E` accepts divergence from the assertions at
sets
({ref "machine-layer-fvmmachineinvariant"}[`FVM.Core.Machine.Invariant`] has both translations). The
link spares a proof those sets: its ghost is the snapshot itself.


## Fixing the reader
%%%
tag := "machine-layer-fixing-the-reader"
%%%

A semantics that reads oracles
({ref "ideas-what-the-effects-and-choice-layers-add"}[What the effects and choice layers add]) is a
frame semantics over `ReaderT ρ m` ({name}`ReaderT`), whose reader value holds them. The machine
passes the same reader value to every primitive, so a run with the reader value `r` is a run of the
reader-free frame semantics `F.at r` ({name}`FVM.FrameSem.at`), which fixes `r` in every primitive:

```lean
example {ρ : Type} (F' : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (c : C) :
    (callBig F' c).run r = callBig (F'.at r) c :=
  callBig_run_reader F' r c
```

So every theorem proved for an arbitrary frame semantics holds for every reader value. Fixing the
reader is one case of a general fact: an iteration morphism ({name}`FVM.IterMorph`,
{ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop]) commutes with
the machine and the big step ({ref "machine-layer-fvmmachinemorph"}[`FVM.Core.Machine.Morph`]). The
effects layer fixes its oracles this way
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]).

# Budgets
%%%
tag := "machine-layer-budgets-and-cuts"
%%%

A _budget_ is the most of a resource, such as the frames on the stack, that a run may use; a run
that would go beyond it stops with an _overflow_. A proof about a program usually assumes enough of
the resource, while a language's definition may have to stop where a real machine would. This part
says where a budget sits in a frame semantics, and what relating a run under a budget to the run
without must prove. FVM relates the two on the monad of the effects layer, in which languages are
defined ({ref "effects-layer-one-computation-under-two-budgets"}[One computation under two
budgets]).

## A budget as a parameter
%%%
tag := "machine-layer-a-budget-as-a-parameter"
%%%

By rule 1, a budget is a parameter of the frame semantics, `sem : Option Nat → FrameSem m C Fr R`,
with {name Option.none}`none` for no budget and `some b` for a budget of `b`. The check sits in
the primitive that uses the resource: {name FVM.FrameSem.init}`init` for a new frame,
{name FVM.FrameSem.fstep}`fstep` for a resource used inside a frame. Such a place, where a primitive
uses the resource and checks that it stays within the budget, is a _charge_. The theorems compare
`sem (some b)` with `sem none` on the same calls, and outside its charges a primitive does the same
under both.

## Budget soundness and completeness
%%%
tag := "machine-layer-budget-soundness-and-completeness"
%%%

Two statements relate the bounded run of a call to its unbounded run, when the primitives of both
never diverge ({name}`FVM.FrameSem.PrimsNoDivAll`):

- _soundness_: a bounded run that does not end in an overflow is the unbounded run;
- _completeness_: an unbounded run that stays within the budget is the bounded run.

Soundness alone cannot tell a good budget from one that overflows at every call, which meets it
trivially. Completeness shows that the budget stops only the runs that exceed it. Soundness is
what carries a contract between the two runs, with no bound on the run: a contract proved with no
budget holds under the budget once an overflow is an allowed outcome, and one proved under the
budget that rules the overflow out holds with no budget
({name}`FVM.SemM.BudgetRel.callBig_triple_of_unbounded`,
{name}`FVM.SemM.BudgetRel.callBig_triple_of_bounded`).

"Within the budget" needs the most the run ever used, which the final state does not show. So
completeness is stated against a _high-water mark_ `peak : σ → Nat`, a ghost part of the state that
records it. The peak is the most of the resource used so far, not the amount in use. When no step
lowers the peak, its final value bounds the use at every point of the run, so a run that ends
within the budget stayed within it. The amount in use could not serve: a run that ends with an
empty stack may have gone beyond the budget in between.

Take a variant of `down` that counts its frames in its state, charges a frame in
{name FVM.FrameSem.init}`init`, and records the peak. The run of `down 2` has three frames at the
call of `down 0` and none when it ends, while its peak ends at 3. A budget of three frames lets it
end; a budget of two stops it with an overflow at the call of `down 0`.

*Design.* Under a budget, every computation of the semantics has two versions, bounded and
unbounded, which differ only at the charges. FVM relates the two versions of each computation by
soundness and completeness as above, read on how its run ends
({ref "effects-layer-one-computation-under-two-budgets"}[One computation under two budgets]), and
rules build the relation of a compound computation from those of its parts. A part that never
looks at the budget is the same computation under both versions, related to itself at no cost, so
only a charge needs a lemma. One condition on the peak remains: after a charge, the rest of the
computation must not lower it, since the end of the run must bound what the charge used.

The rejected alternative asks completeness of each primitive separately, with a proof for every
primitive, though most never look at the budget. For a whole run, completeness needs one of two
facts: that no unbounded machine step lowers the peak, a fact about every primitive; or that the
unbounded run stays within the budget at every configuration it reaches and at its end, a fact
about that one run ({ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]).

*Limits.* When the bounded run overflows, the unbounded run goes on, and soundness says nothing of
it. On a base that keeps the events of a run, the bounded run takes the unbounded run's steps to a
configuration from which its own next step overflows, so its events before that step are a prefix
of the unbounded run's ({ref "trace-layer-budgets-on-the-trace-base"}[Budgets on the trace base]).
What the step that overflows emits is compared with nothing.

# Result views and the monad `SemB`
%%%
tag := "machine-layer-result-views-and-the-monad-semb"
%%%

An unrolling is below its loop, an order between programs. Read on a monad that reports how runs
end, it becomes a statement about results.

## The monad `SemB` and its base
%%%
tag := "machine-layer-the-monad-semb-and-its-base"
%%%

The theorems about runs are stated on the monad {name}`FVM.SemB`
({ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds]). `SemB ε σ B` is
`ExceptT ε (StateT σ B)`, over a _base_ `B`. Its _outcomes_, of type `ε`, are the ways a run stops
without a result, other than running forever, such as an error; an outcome keeps the state, of
type `σ`. The run of a program from a state is a computation of the base, whose value pairs the
result or outcome with the final state.

A base is any monad with the type classes that the lower layers ask of a monad, and the two of this
section. FVM gives them to three bases, which differ in what they keep of a run
({ref "bases"}[The bases]): {name}`Option`, the log base, and the trace base, which keeps the events
of a run even when it never ends.

The theorems ask only whether a run ended, and how, which the base's result view
{name}`FVM.ResultView` answers. A view reads a run from a _position_, what the base holds when the
run starts: `view x i` is `some (a, j)` when the run of `x` from the position `i` ended with `a` at
the position `j`, and {name Option.none}`none` when it did not end. Over {name}`Option` a position
holds nothing; over a base that records events, it holds the events so far
({ref "bases"}[The bases]). For instance, an outcome ends where it started, with the state at the
throw:

```lean
variable {ε σ : Type} {B : Type → Type} [Monad B] [LawfulMonad B] [∀ α, CCPO (B α)] [MonoBind B]
  [BindAdm B] [Stuck B] [ResultView B]

example {α : Type} (e : ε) (s : σ) (i : ResultView.Pos B) :
    view ((throw e : SemB ε σ B α).run s) i = some ((.error e, s), i) := by
  rw [SemB.run_throw, ResultView.view_pure]
```

A run of {name FVM.SemB}`SemB` thus starts from two things: the state `s`, which the program reads
and writes and an outcome keeps, and the position `i`, which the base holds and only a lifted
computation of the base changes ({ref "bases-the-log-base"}[The log base] records events so).

Five laws tie the view to the monad and to the order on runs; the
{ref "machine-layer-fvmmachineview"}[reference] lists them with the instances. The one that the
next section uses says that a run more defined than an ended run ends the same way. For triples, a
base also needs {name}`FVM.ResultView.Logic`, which reads an assertion at a position.

*Design.* The view starts from a position because a run that reads a state, as the log base's
does, is a function of its start state. It is a type class because a base that keeps nothing suits
executable checks and a log or a trace suits statements about events, and the same theorems are
wanted on each ({ref "bases-choosing-a-base"}[Choosing a base]).

Outcomes sit outside the state so that an outcome keeps the state at the throw: in the other order,
setting the state and then throwing would be just throwing.

## Bounded checks
%%%
tag := "machine-layer-bounded-checks"
%%%

The unrolling `iterFuel step k` ({name}`FVM.iterFuel`) runs a loop for at most `k` steps; where
the fuel runs out it continues with {name FVM.Stuck.stuck}`stuck`, a bottom that computes
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]). An unrolling is below
the loop, and a run more defined than an ended run ends the same way, so what the unrolling reaches,
the loop reaches. On every base with a view:

- an outcome found within `k` steps is the loop's, with the same state and position: a bug found
  by a bounded check is real;
- a property of every ended run of the unrolling holds of every run of the loop that ends within
  `k` steps; longer runs are unconstrained;
- the _unwinding assertion_: a total-correctness triple of the unrolling, which rules out running
  out of fuel, is a triple of the loop. It needs enough fuel `k`, but no invariant and no
  measure.

```lean
example {S : Type} {step : S → SemB ε σ B (S ⊕ R)} {k : Nat} {s : S} {st st' : σ}
    {i j : ResultView.Pos B} {e : ε}
    (h : view ((iterFuel step k s).run st) i = some ((.error e, st'), j)) :
    view ((iter step s).run st) i = some ((.error e, st'), j) :=
  SemB.bounded_bug_real h
```

A triple on {name FVM.SemB}`SemB` has a pair as its exception postcondition: the _outcome
postcondition_ `EU`, an assertion on an outcome and its state, then the base's part
({ref "background-exception-postconditions"}[Exception postconditions]). The base's part
`ResultView.Logic.total B` ({name}`FVM.ResultView.Logic.total`) rejects every run without a result,
so a proof of the unrolling by `vcgen` shows that the out-of-fuel paths cannot happen. The triple
then holds of the loop, with any base part `Q`:

```lean
variable {PB EB : Type} [Assertion PB] [Assertion EB] [WPMonad B PB EB] [ResultView.Logic B PB EB]

example {S : Type} (step : S → SemB ε σ B (S ⊕ R)) (k : Nat) (s : S) (pre : σ → PB)
    (post : R → σ → PB) (EU : ε → σ → PB) (Q : EB)
    (h : Triple (iterFuel step k s) pre post (EU, ResultView.Logic.total B)) :
    Triple (iter step s) pre post (EU, Q) :=
  SemB.iter_of_iterFuel_total step k s pre post EU Q h
```

## Time travel
%%%
tag := "machine-layer-time-travel"
%%%

A _behaviour_ is what a run shows: its result or outcome, its final state, and what the base
recorded. A _refinement_ compares programs by their behaviours, and may read a class of outcomes as
any behaviour, as a language does when a program that can reach such an outcome has no meaning at
all. This _any-behaviour reading_ looks at every resolution of the internal choices at once: if the
run under one resolution reaches such an outcome, every behaviour is allowed, under every
resolution.

This is _time travel_. A behaviour includes what the base recorded before the outcome, such as
events, and this reading also allows behaviours without them, even ones that depart from what the
run did before reaching the outcome. An outcome reached late in a run thus acts back on what the
run did earlier.

FVM reads these outcomes as ordinary ones: the run stops, keeping its state and what the base
recorded, and a proof's postcondition excludes them. The two readings agree on every _non-trivial_
specification, one that rules out at least one behaviour. Take any type `O` of resolutions of the
internal choices, a predicate `isUB o` that says the run under `o` reaches the class, and the
behaviour `obs o` of that run. {name}`FVM.BehAny` gives the behaviours under the any-behaviour
reading: every behaviour once the run under one resolution reaches the class, as the first example
shows, and otherwise the behaviours of the runs. The second example is the agreement of the two
readings:

```lean
example {O Beh : Type} (isUB : O → Prop) (obs : O → Beh) (o : O) (h : isUB o) (b : Beh) :
    BehAny isUB obs b :=
  .inl ⟨o, h⟩

example {O Beh : Type} (isUB : O → Prop) (obs : O → Beh) (Q : Beh → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ b, BehAny isUB obs b → Q b) ↔ ∀ o, ¬ isUB o ∧ Q (obs o) :=
  behAny_iff_exc isUB obs Q hQ
```

So a proof that excludes the class under every resolution also holds under the any-behaviour
reading.

The name `isUB` recalls undefined behaviour, the usual such class. On {name FVM.SemB}`SemB` the runs
are a family `x : O → SemB ε σ B α`, one run per resolution, and a behaviour is a computation of the
base. A run reaches the class ({name}`FVM.SemB.ReachesUB`) when its view ends with an outcome `e`
such that `isUB e`:

```lean
example {O α : Type} (isUB : ε → Prop) (x : O → SemB ε σ B α) (s : σ) (i : ResultView.Pos B)
    (Q : B (Except ε α × σ) → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ b, SemB.behAny isUB x s i b → Q b) ↔
      ∀ o, ¬ SemB.ReachesUB isUB (x o) s i ∧ Q ((x o).run s) :=
  SemB.behAny_iff_exc isUB x s i Q hQ
```

{name}`FVM.SemB.behAny_iff_wp` restates this with weakest preconditions: the behaviours in the
any-behaviour reading meet a non-trivial specification iff the program meets it under every
resolution, with the class excluded from the outcome postcondition. An outcome postcondition that
accepts the class is unsound under that reading ({name}`FVM.SemB.ub_post_true_unsound`), so
contracts never accept it.

*Design.* Proofs use the exception reading, which composes: `vcgen` handles the outcome as an
exception, and a contract states that it does not happen. The any-behaviour reading is the one a
refinement uses: the choice layer's refinement reads a class of outcomes this way
({ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]) and carries
triples along itself ({ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement]).
So the exception reading is sound for any refinement in which every behaviour of the target is a
behaviour of the source under the any-behaviour reading.

*Limits.* A run reaches the class only by an outcome. A language that also reads divergence as any
behaviour rules it out with the divergence postcondition. For silent divergence of the run, see
{ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps]; for that
of one activation, {ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an
activation].

# How the parts fit
%%%
tag := "machine-layer-how-the-parts-fit"
%%%

Each law of the layer carries a fact from one semantics, or one form of a program, to another, in
the order of the chapter:

:::table +header
*
  * a fact about
  * holds of
  * by
*
  * one activation, for every meaning of calls that has the property
  * the big step
  * fixpoint induction, {name}`FVM.callBig_induct`
*
  * a finished prefix of machine steps
  * the machine and the big step
  * {name}`FVM.runM_eq_stepN`, {name}`FVM.callBig_of_stepN_inr`
*
  * the big step
  * the machine, from every configuration
  * {name}`FVM.runM_eq_denM`; from a call on the empty stack, {name}`FVM.runM_call_nil`
*
  * a triple on the big step
  * the machine
  * {name}`FVM.transfer_nil`
*
  * the block loop, given a compression equation
  * the big step
  * {name}`FVM.callBig_block`
*
  * one triple per primitive, a frame invariant
  * every call, on the big step and on the machine
  * {name}`FVM.FrameInv.callBig`, {name}`FVM.FrameInv.runM_call_nil`
*
  * every frame semantics
  * a frame semantics over `ReaderT ρ m`, at each reader value
  * {name}`FVM.callBig_run_reader`
*
  * an unrolling of a loop on {name FVM.SemB}`SemB`
  * the loop
  * {name}`FVM.SemB.bounded_bug_real`; for a total triple, {name}`FVM.SemB.iter_of_iterFuel_total`
*
  * a class of outcomes read as an exception
  * the same class read as any behaviour, for a specification that rules out some behaviour
  * {name}`FVM.SemB.behAny_iff_wp`
:::

A proof block by block chains three rows: the block loop gives the big step's unfolding, fixpoint
induction proves the contract on the big step, and the transfer moves it to the machine
({ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to end]).

Each part asks type classes of the monad ({ref "background-what-each-layer-needs"}[What each layer
needs]). The fixpoints need {name Lean.Order.CCPO}`CCPO` and {name Lean.Order.MonoBind}`MonoBind`;
the equality of the two semantics also {name}`LawfulMonad` and {name}`FVM.BindAdm`; contracts
{name Std.WP.WPMonad}`WPMonad`, and {name}`FVM.PartialWP` for partial correctness; observing runs
{name}`FVM.ResultView`, and {name}`FVM.ResultView.Logic` for triples about them.

# What the layer leaves open
%%%
tag := "machine-layer-what-the-layer-leaves-open"
%%%

- *Termination through invariants.* A frame invariant, with or without linked ghosts, is proved by
  partial-correctness induction and says nothing about termination. A total contract comes from
  the total recursion rule, with a measure on calls.
- *The language's part of a proof.* FVM reduces the compression equation to one case per kind of
  step and gives a lemma for each step of the proof pipeline. The equation itself, the cut map, the
  triple of each block, and the few lines that chain the steps are the language's.
- *What a run that never ends does.* A result view reports only how a run ends, so a bounded check
  says nothing of what a run that never ends does along the way. The {ref "trace-layer"}[trace
  layer] reads such runs by their events.
- *Several threads.* The machine runs one stack of activations. Threads that share a memory are the
  {ref "pool-layer"}[pool]'s, in the Concurrency libraries.

```lean -show
end MachineLayer
```

# Reference
%%%
tag := "machine-layer-reference"
%%%

Modules `FVM.Core.Machine.*`, gathered by `FVM.Core.Machine`, one section each. Every section lists
its declarations, then shows the docstrings of the main ones.

{include 2 FVMManual.Machine.Reference.Frame}

{include 2 FVMManual.Machine.Reference.SmallStep}

{include 2 FVMManual.Machine.Reference.Compress}

{include 2 FVMManual.Machine.Reference.Transfer}

{include 2 FVMManual.Machine.Reference.Morph}

{include 2 FVMManual.Machine.Reference.Invariant}

{include 2 FVMManual.Machine.Reference.InvariantLink}

{include 2 FVMManual.Machine.Reference.View}

{include 2 FVMManual.Machine.Reference.Stack}

{include 2 FVMManual.Machine.Reference.StackLogic}

{include 2 FVMManual.Machine.Reference.Bounded}

{include 2 FVMManual.Machine.Reference.TimeTravel}

{include 2 FVMManual.Machine.Reference.Contracts}

## Using the machine layer
%%%
tag := "machine-layer-using-the-machine-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a frame semantics `F`
  * the big step and the machine, equal from every configuration
  * {name}`FVM.callBig`, {name}`FVM.runM`, {name}`FVM.runM_eq_denM`, {name}`FVM.runM_call_nil`
*
  * a block step and its compression equation
  * the big step as a loop over block entries
  * {name}`FVM.comp_eq_of_step`, one case per kind of step; then {name}`FVM.callBig_block`
*
  * a contract, a cut map, and a triple of each block
  * the contract on the big step and on the machine
  * {name}`FVM.callBig_induct_block`, {name}`FVM.runBM_partial` and `vcgen`, then
    {name}`FVM.transfer_nil`
    ({ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to end])
*
  * a contract on the big step
  * the contract on the machine, from any stack
  * {name}`FVM.transfer_nil`; above suspended frames, {name}`FVM.transfer_call`
*
  * a triple of each primitive, from a frame invariant
  * a property of every run
  * {name}`FVM.FrameInv.callBig`, {name}`FVM.FrameInv.runM_call_nil`
*
  * the same, with a callee's ghost related to its caller's, such as the state at the call
  * a property of every run that relates the end of a call to its start
  * {name}`FVM.FrameInvLink.callBig`, {name}`FVM.FrameInvLink.runM_call_nil`
*
  * a contract, and a triple of one activation for a meaning of calls that meets it
  * the contract on the big step, partial, with a ghost, or total
  * {name}`FVM.callBig_rec_partial`, {name}`FVM.callBig_rec_partial_ghost`,
    {name}`FVM.callBig_rec_total`, {name}`FVM.callBig_rec_total_wf`
*
  * a frame semantics over `ReaderT ρ m`
  * the same theorems for every reader value
  * {name}`FVM.FrameSem.at`, {name}`FVM.callBig_run_reader`; for the effects layer's monad,
    {ref "effects-layer-the-machine-at-every-oracle"}[The machine at every oracle]
*
  * a budget as a parameter, and the two versions of each machine step related within it
  * budget soundness and completeness, on calls and on step sequences; a contract carried between
    the bounded and the unbounded call
  * the effects layer's {name}`FVM.SemM.BudgetRel`
    ({ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]); for contracts,
    {name}`FVM.SemM.BudgetRel.callBig_triple_of_unbounded` and
    {name}`FVM.SemM.BudgetRel.callBig_triple_of_bounded`
*
  * an unrolling, checked by computation or by `vcgen`
  * an outcome or a triple of the loop
  * {name}`FVM.SemB.bounded_bug_real`, {name}`FVM.SemB.iter_of_iterFuel_total`
*
  * a non-trivial specification met under every resolution, with the class `isUB` excluded from
    the outcome postcondition
  * the same specification under the any-behaviour reading
  * {name}`FVM.SemB.behAny_iff_wp`
:::
