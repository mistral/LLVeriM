import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.PoolGraph
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The main ideas" =>
%%%
tag := "ideas"
%%%

This chapter tours the four stages of FVM's {ref "fvm"}[pipeline] in its first six sections:
commands, composed into blocks, brought to one step that a
{ref "background-a-loop-as-a-least-fixpoint"}[least fixpoint] repeats, then verification conditions.
The sections after them sum up, for each higher layer and for the
{ref "concurrency-libraries"}[Concurrency libraries], which give threads a meaning, the problem each
solves and its main results; one more follows undefined behaviour from one thread to a pool, and the
last lists what a language supplies. Each section links to the chapter that develops it, and the
terms of order theory link to {ref "base-layer"}[the base layer's chapter], which teaches them. Each
example applies a result to arbitrary parameters, declared with `variable`.

```lean -show
namespace Ideas
```

```lean
open Lean.Order Std.WP FVM
```

# Commands
%%%
tag := "ideas-commands"
%%%

A _command_ is a single action `x : m α` in the language's monad `m`, such as reading a state or
throwing an exception. Besides {name}`Monad` and {name}`LawfulMonad`, the monad has two order type
classes from Lean, which the fixpoint needs.

{name}`CCPO` orders the computations of each type by how defined they are, as a
{name}`PartialOrder` written {name Lean.Order.PartialOrder.rel}`x ⊑ y`. Every _chain_, a set of
computations any two of which are comparable, has a _supremum_, its least upper bound
({ref "background-chains-and-the-bottom"}[Chains and the bottom]). The least computation
{name Lean.Order.bot}`⊥`, the _bottom_, is a run that never ends, a _divergence_. Divergence is not
an error, since a program that never stops can be correct. {name}`MonoBind` says that bind preserves
the order.

```lean
variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]
  {α β S C Fr R : Type}

example (x : m α) : (⊥ : m α) ⊑ x :=
  bot_le x
```

{ref "background-what-each-layer-needs"}[What each layer needs] lists every type class that FVM asks
of a monad, and the layer that asks it. A command may also take an internal choice or receive an
answer from outside the program ({ref "ideas-what-the-effects-and-choice-layers-add"}[What the
effects and choice layers add]).

# Blocks
%%%
tag := "ideas-blocks"
%%%

A _block_ is a loop-free program of commands, composed with bind, `>>=`, that ends with a _control
decision_: a value that says what happens next. In its simplest form, the decision is "continue
with a new state `s`" or "leave with a result `r`", a value `.inl s` or `.inr r` of the sum type
`S ⊕ R` ({name}`Sum`). A block that starts from a state is then a _step function_
`step : S → m (S ⊕ R)`, and the loop operator {name}`FVM.iter` repeats it: `iter step s` runs the
block from `s`, then from each new state, until it leaves
({ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]). The next two sections
bring programs of many blocks, and functions that call each other, to this one form.

Composition keeps what the fixpoint needs. By {name}`MonoBind`, more defined commands give a more
defined block: the first example of this section joins its two halves, one for the computation
that bind runs first and one for the code after it. Proofs about loops need one more type class. A
proof by
{ref "background-fixpoint-induction"}[fixpoint induction] carries a property through every
approximation of a loop, so the property must be _admissible_ ({name}`admissible`): when every
element of a chain has it, so does the supremum. A proof often bounds a loop `x` followed by more
code `k` by some `c`, as `x >>= k ⊑ c`, and monotonicity alone does not make that admissible.
{name}`FVM.BindAdm` states that it is, for every `k` and `c`, as the second example shows
({ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a monad]).

```lean
variable [BindAdm m]

example {x x' : m α} {f f' : α → m β} (hx : x ⊑ x') (hf : ∀ a, f a ⊑ f' a) :
    x >>= f ⊑ x' >>= f' :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hf)

example (k : α → m β) (c : m β) : admissible (fun x : m α => x >>= k ⊑ c) :=
  BindAdm.adm k c
```

# Control-flow graphs
%%%
tag := "ideas-control-flow-graphs"
%%%

A _control-flow graph_ is a program of several blocks, each named by a _label_ of a type `Label`. A
block ends by _jumping_ to a label with _arguments_ of a type `Args`, the values the next block
starts from, or by returning a result of type `R`.

A jump is an exception. Blocks run in the _block monad_ {name}`FVM.BM`, defined as
`BM Label Args m := ExceptT (Label × Args) m`: an {name}`ExceptT` whose exceptions are jumps.
Returning `r` is `pure r`, and `jump l args` ({name}`FVM.jump`) throws `(l, args)`. The throw ends
the block at once, as a jump does. It also lets the program logic ask for an _assertion_, a
property of the state, at every jump target
({ref "ideas-verification-conditions"}[Verification conditions]).

The graph is one function `blocks : Label × Args → BM Label Args m R`, which gives the block entered
at each label with its arguments. {name}`FVM.blockStep` turns the run of a block into a control
decision: a thrown jump `(l, args)` becomes "continue at `(l, args)`", and a return `r` becomes
"leave with `r`". The loop state is the pair of the next label and its arguments, and
{name}`FVM.runBM` runs the graph as {name}`FVM.iter` of that step:

```lean
variable {Label Args : Type}

example (blocks : Label × Args → BM Label Args m R) :
    runBM blocks = iter (fun j => blockStep (blocks j)) :=
  rfl

example (l : Label) (args : Args) :
    blockStep (jump l args : BM Label Args m R) = pure (.inl (l, args)) :=
  blockStep_jump l args

example (r : R) : blockStep (pure r : BM Label Args m R) = pure (.inr r) :=
  blockStep_pure r
```

The {ref "logic-layer-jumps-as-exceptions"}[program-logic layer] develops control-flow graphs.

# Calls
%%%
tag := "ideas-calls"
%%%

Functions that call each other come to one step too. An _activation_ is one run of a function, from
its call to its return, and a _frame_, of a type `Fr`, is the state of an activation: where it is
in the function's code, and the values it holds. A _call_, of a type `C`, gives a callee and its
arguments, and `R` is the type of results. A frame that has made a call and waits for the callee's
result is a _suspended frame_.

A language describes its functions by a _frame semantics_ {name}`FVM.FrameSem`, here
`F : FrameSem m C Fr R`, with three _primitives_ on frames:

- {name FVM.FrameSem.init}`init` sets up the callee's frame for a call `c`;
- {name FVM.FrameSem.fstep}`fstep`, a _frame's step_, runs a frame `fr` to its next control
  decision, which has three cases: continue with a new frame (`.inl fr'`), return a
  result (`.inr (.inl r)`), or request the call `c` and suspend as the frame `susp`
  (`.inr (.inr (c, susp))`);
- {name FVM.FrameSem.resume}`resume` gives the callee's result `r` to a suspended frame `susp`,
  which continues or returns.

A frame semantics obeys three rules
({ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics]):

- a _setting_, a value such as a budget that selects a variant of the semantics, is a parameter of
  the frame semantics, not a value read from the monad, so that the theorems about budgets compare
  two frame semantics on the same calls;
- its primitives neither loop nor call: to loop, {name FVM.FrameSem.fstep}`fstep` continues, and
  to call, it requests the call, so the recursion lives in FVM alone, and every activation has a
  frame of its own, which the machine of {ref "ideas-the-fixpoint"}[The fixpoint] keeps on its
  stack;
- a block is entered only at its start, and a call resumes after itself, so that what is left of a
  block shrinks at each step, which proofs block by block use.

The _big step_ is the semantics of calls in which a call means the callee's whole run. It runs an
activation as a loop over its frames, the _frame loop_, whose round is the _big-step frame step_
{name}`FVM.bigStep`. Given a meaning `call : C → m R` for calls, that round runs a frame's step and
passes a continue or a return through. It answers a call request by running `call c`, the callee's
whole run, then resuming the suspended frame with the result.

The big step {name}`FVM.callBig` sets up the callee's frame and repeats the big-step frame step with
{name}`FVM.iter`, where the meaning of calls is {name}`FVM.callBig` itself:

```lean
variable (F : FrameSem m C Fr R)

example (c : C) : callBig F c = (F.init c >>= iter (bigStep F (callBig F))) :=
  callBig_unfold F c
```

{name}`FVM.callBig` appears in its own definition. Like {name}`FVM.iter`, it is defined as a least
fixpoint ({ref "ideas-the-fixpoint"}[The fixpoint]). The
{ref "machine-layer-frame-semantics"}[machine layer] develops frame semantics and the big step.

# The fixpoint
%%%
tag := "ideas-the-fixpoint"
%%%

Every program now has one step, and one loop operator repeats it, {name}`FVM.iter`. It is the least
solution of its unfolding equation, so a loop that never leaves has no value. What such a loop keeps
depends on the _base_, the innermost monad of the language's monad, which says how runs end and
what they record ({ref "bases"}[The bases]). Over the base {name}`Option` the loop is the bottom
and keeps nothing; over the trace base, a base that records events, it keeps the events it emitted
({ref "bases-why-a-divergence-keeps-its-partial-trace"}[Why a divergence keeps its partial
trace]):

```lean
example (step : S → m (S ⊕ R)) (s : S) :
    iter step s = (step s >>= fun | .inl s' => iter step s' | .inr r => pure r) :=
  iter_unfold step s
```

Both {name}`FVM.iter` and {name}`FVM.callBig` are defined with Lean's keyword `partial_fixpoint`,
which gives a recursive definition the least solution of its equation. It needs only {name}`CCPO`
and {name}`MonoBind`, and a proof that the definition is monotone: given a more defined function
for its recursive calls, it gives a more defined result. FVM gives that proof once for its loops,
its control-flow graphs and its big step, so a language described by a frame semantics proves
nothing about its fixpoints. A function that a language defines directly with `partial_fixpoint`
may need a monotonicity lemma of its own
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]).

Lean's kernel, which checks a proof by `rfl` or `decide`, cannot evaluate a least fixpoint: Lean
picks its supremum by classical choice. An _unrolling_ {name}`FVM.iterFuel` runs a loop for at most
a given number of steps, then continues with a _computable bottom_ ({name}`FVM.Stuck`,
{name Option.none}`none` over {name}`Option`), so it evaluates where the loop does not
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]).

The _machine_ {name}`FVM.runM` runs a frame semantics another way: one loop that runs at most one
primitive per step, with the suspended frames on an explicit stack. FVM has both because each suits
a different use. The big step unfolds one activation at a time, so a function is proved against its
contract. The machine can be stopped after any number of steps and checked, its stack can be
measured, and, on the trace base when no primitive diverges, it is the run of a step function with
no monad ({ref "trace-layer-adequacy-of-the-machine"}[Adequacy of the machine]).

FVM proves the two equal once, so a proof on one holds on the other. The proof bounds a computation
followed by more code, so it needs {name}`FVM.BindAdm`. Here `.call c []` is a call `c` above an
empty stack:

```lean
example (c : C) : runM F (.call c []) = callBig F c :=
  runM_call_nil F c
```

The {ref "iteration-layer"}[iteration layer] develops loops, and the
{ref "machine-layer-the-big-step-and-the-machine"}[machine layer] the machine.

# Verification conditions
%%%
tag := "ideas-verification-conditions"
%%%

Lean's library `Std.WP` gives each command a
{ref "background-triples-and-weakest-preconditions"}[weakest precondition], through the type class
{name}`WPMonad`. An instance `WPMonad m Pred EPred` fixes `Pred`, the type of assertions, and
`EPred`, that of exception postconditions; both are instances of {name}`Assertion`, which orders
them by entailment.

A triple `⦃ P ⦄ x ⦃ Q; E ⦄`, the structure {name}`Triple`, says that from a state where the
precondition `P` holds, a run of `x` that returns `a` meets the postcondition `Q a`, and any other
run meets the _exception postcondition_ `E`. `E` has a part for each kind of exception, and a
_divergence postcondition_ for a run that never ends. The tactic `vcgen` walks a block and leaves
plain goals, the _verification conditions_.

```lean
variable {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
```

FVM carries triples through the fixpoint with _Floyd rules_, which prove a loop from a triple of
one step and an _invariant_ `I` on loop states. _Partial correctness_ accepts divergence, and is
proved by {ref "background-fixpoint-induction"}[fixpoint induction], which needs an admissible
triple ({ref "background-partial-and-total-correctness"}[Partial and total correctness]). An
admissible property holds of the bottom, so such a triple must accept a run that never ends. The
type class {name}`FVM.PartialWP` makes a triple admissible under a side condition `divOK P E` on
its precondition and exception postcondition, which depends on the base. Over {name}`Option`, it
says that the divergence postcondition holds wherever `P` does
({ref "logic-layer-admissible-triples"}[Admissible triples]).

```lean
example {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK]
    (step : S → m (S ⊕ R)) (I : S → Pred) (Q : R → Pred) (E : EPred)
    (hdiv : ∀ s, divOK (I s) E)
    (hstep : ∀ s, ⦃ I s ⦄ step s ⦃ fun | .inl s' => I s' | .inr r => Q r; E ⦄) :
    ∀ s, ⦃ I s ⦄ iter step s ⦃ Q; E ⦄ :=
  iter_partial I hdiv hstep
```

_Total correctness_ rejects divergence, so its rule replaces fixpoint induction by a _measure_, a
natural number on loop states that decreases each time the loop goes round. Control-flow graphs
have the same two rules, and a recursive function is proved against a _contract_, a triple for
every call.

So `vcgen` reduces a whole loop, graph or call to verification conditions about one step: one for
each way the step can end, going round again (for a graph, a jump) or leaving, and the side
conditions of the rule, such as `divOK`. A contract proved on the big step holds on the machine, by
rewriting with their equality. The {ref "logic-layer"}[program-logic layer] develops the rules, and
the machine layer walks the whole pipeline on arbitrary parameters
({ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to end]).

# What the machine layer adds
%%%
tag := "ideas-what-the-machine-layer-adds"
%%%

The pipeline proves contracts. A reviewer also needs to know what runs do: whether a bounded check
proves anything, and how a language's undefined behaviour is read.

The machine layer states such theorems about runs, on the monad {name}`FVM.SemB`. In `SemB ε σ B`,
an {name}`ExceptT` over a {name}`StateT`, the exceptions are _outcomes_, of a type `ε`: the ways a
run stops without a result, other than running forever, such as an exit or undefined behaviour. An
outcome keeps the state, of a type `σ`, at the throw. The innermost monad `B` is the base
({ref "ideas-the-fixpoint"}[The fixpoint]). The theorems ask only whether a run ended, and how,
which the base's _result view_ {name}`FVM.ResultView` answers from a _position_, what the base holds
when the run starts: nothing for {name}`Option`, the events emitted so far for the trace base.

The theorems use only the laws of the view
({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]), so they hold on
every base that has one. Two of them:

- _Bounded checks._ What an unrolling reaches, the loop reaches, so a bug that an unrolling finds
  is real ({ref "machine-layer-bounded-checks"}[Bounded checks]).
- _Time travel._ An outcome read as "anything may happen", such as undefined behaviour, allows every
  behaviour, even one without what the run did before it. FVM's proofs read it as an ordinary
  outcome, which a postcondition excludes, and the two readings agree on every specification that
  rules out at least one behaviour ({ref "ideas-undefined-behaviour"}[Undefined behaviour, from one
  thread to a pool]).

# What the trace layer adds
%%%
tag := "ideas-what-the-trace-layer-adds"
%%%

Over {name}`Option` a run that never ends keeps nothing, and over the log base it loses even the
events it recorded, so a proof cannot say what a program that runs forever does along the way. The
trace layer gives FVM a base whose runs keep their events even when they never end, the _trace
base_ `T E` ({name}`FVM.T`). The events of a run, values of a type `E`, are what it shows outside
({ref "bases-events-histories-and-streams"}[Events, histories and streams]). A run of the trace base
either halts, with its finite list of events, or never ends and keeps the events it has emitted,
possibly infinitely many ({ref "bases-the-trace-base-t"}[The trace base `T`]).

The trace base has every type class of the lower layers, so their theorems apply to it. On it, FVM
states:

- _Divergence postconditions on the whole trace._ A specification can ask a run that never ends to
  emit events forever, or every event it emits to meet a predicate
  ({ref "bases-divergence-postconditions"}[Divergence postconditions]).
- _Three kinds of run._ A run of a loop whose step is built from returning, emitting and bind
  halts, diverges _silently_, with finitely many events, or diverges _eventfully_, with infinitely
  many ({ref "trace-layer-classifying-runs"}[Classifying runs]). For an _event step_, a step
  function with no monad that lists the events of each step, a measure that decreases on every
  silent step rules out the silent kind
  ({ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps]).
- _Requirements of activations._ A language may require some activations of its functions to make
  progress, or to return. FVM states when one activation breaks either requirement. A rule proves
  progress one activation at a time; for returns, FVM reduces the requirement to a proof that each
  activation that owes one returns
  ({ref "trace-layer-activations-that-owe-progress"}[Requirements of activations]).

# What the effects and choice layers add
%%%
tag := "ideas-what-the-effects-and-choice-layers-add"
%%%

A command may take an _internal choice_, a point where the language's definition lets a run go more
than one way, such as where a new memory block is placed, and may receive answers from outside the
program. A language whose commands take such choices, change a state, emit events and stop with
outcomes needs one monad for all of these, in which a proof covers every way the choices go. It
also needs a way to tell when one program may replace another, as a compiler's transformation must.

FVM resolves internal choices with an _oracle_, a function from indices to answers that a reader in
the monad ({name}`ReaderT`) holds. Each choice reads the answer at the next index, which a counter
in the state keeps, and that answer fixes the way the run goes. So one oracle is a _resolution of
the internal choices_.

An oracle, rather than a monad of sets of results, keeps a run deterministic once its oracles are
fixed. One definition then serves both to run a program that halts, by compiled code or by an
unrolling, and to prove it: a triple holds at every oracle
({ref "effects-layer-why-the-oracle-is-a-reader"}[Why the oracles are in a reader]). The choices of
a run also become a value that a theorem can quantify over: a refinement matches each resolution of
the target's choices with one of the source's ({ref "choice-layer-matching-runs"}[Matching runs]).

The effects layer fixes the monad and how a command reads an oracle; the choice layer builds on it
the commands that decode the answers, and refinement. The monad is the _semantic monad_ `SemM ε σ E`
({name}`FVM.SemM`), the trace layer's monad {name}`FVM.SemT`, whose runs keep their events, with a
reader of two oracles around it. The _internal oracle_ resolves the internal choices; the
_environment oracle_ gives the answers that a run receives from outside the program
({ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
answers]). By definition:

```lean
example {ε σ E : Type} : SemM ε σ E = ReaderT Orc (SemT ε σ E) := rfl
```

On it, FVM states:

- _Budgets._ A _budget_ is the most of a resource, such as the frames on the stack, that a run
  may use. With primitives that never diverge, a run under a budget that does not overflow is the
  unbounded run, and an unbounded run that stays within the budget is the run under it. So a call
  proved correct without a budget is correct under it, an overflow allowed. A language proves this
  once per place where it charges the resource ({ref "effects-layer-budgets"}[Budgets]).
- _Decoders._ A _decoder_ maps an oracle's answer to one of the values that a choice may
  take, and the triple of the choice asks the postcondition of each of them
  ({ref "choice-layer-decoders"}[Decoders]).
- _Refinement._ A target program refines a source program when every run of the target is matched
  by a run of the source, so that, up to relations on values and states, the target shows only
  behaviours that the source may show. The two share the environment oracle, while the source
  resolves its internal choices its own way ({ref "choice-layer-refinement"}[Refinement]).
- _Congruence._ Refinement is closed under bind, loops and calls, when the source is
  _relocatable_: its run reads the internal oracle only between its start and final counters, and
  runs the same when started at another counter. Loops and calls are matched in lockstep, one step
  of the source for each step of the target, so a transformation that repeats a loop's body or
  inlines a call is not covered ({ref "choice-layer-congruence"}[Congruence]).

# What the memory layer adds
%%%
tag := "ideas-what-the-memory-layer-adds"
%%%

A program that reads and writes memory uses a few cells, while its state holds the whole memory.
The memory layer lets a proof mention only those cells and still conclude that every other cell
keeps its value, for every memory that a language may define.

A language gives its memory as a _memory model_ ({name}`FVM.Memory.MemModel`): a _handler_ that
answers _requests_, such as reading a cell or creating a memory block, and, for each request, its
_footprint_, the cells and records of memory blocks that it may read and write. Its laws come in
three type classes. The main one, {name}`FVM.Memory.LawfulMemModel`, says among other things that a
successful request from a state that meets the model's invariant leaves every existing cell and
record outside its write footprint as it was ({ref "memory-layer-the-laws"}[The laws]). An
assertion describes the part of the memory that a program owns, each item held whole to write it or
in a share to read it; the rest is the _context_
({ref "memory-layer-separation-over-any-memory-model"}[Separation over any memory model]).

On every lawful memory model, FVM states:

- _Locality._ From a memory that meets the model's invariant, a successful request leaves the
  context as it was, provided the program owns in full every existing item that the request writes.
  So the specification of a request, stated on the items it uses, holds inside any larger memory
  ({ref "memory-layer-from-the-laws-to-locality"}[From the laws to locality]).
- _Local triples._ A _local triple_ ({name}`FVM.Memory.LTriple`) says what a program does to the
  part of the memory it owns, and keeps any assertion on the context, on return and on error. Its
  rules cover loops, control-flow graphs and recursive functions, and the tactic `lvcgen` applies
  them to requests, sequences and conditionals
  ({ref "memory-layer-the-program-logic"}[The program logic]).

# What graphs and models add
%%%
tag := "ideas-what-graphs-and-memory-models-add"
%%%

Threads that share a memory can produce outcomes that no interleaving of their steps explains, since
processors and compilers reorder and buffer memory accesses. A _graph model_ says which are allowed
by judging an _execution graph_: each thread's events in program order, with the write that each
read takes its value from (_reads-from_) and the order of the writes to each location (_coherence_).
The models that allow such outcomes are _weak memory models_; _sequential consistency_ (SC), the
classical model of multiprocessors, allows none. The first two Concurrency libraries give the
graphs, a small relational language for models, and SC ({ref "graphs-and-models"}[Graphs and
models]); the weak models of a programming language's atomic accesses and of an instruction set are
the library {ref "graph-models"}[Weak memory models]. On them, FVM states:

- _Checking as the run goes._ Every model of the relational language accepts the _closed
  prefixes_ of the well-formed graphs it accepts: those parts that keep, with each event, the
  events before it in program order and the write it reads from. A graph is _well formed_ when a
  read with a source reads from a write to its location, and the writes to each location are
  totally ordered.
  When the model's consistent graphs also have no cycle of program order, reads-from and the
  causal edges, they are exactly the graphs built one event at a time, each checked on the way
  ({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
  construction]).
- _A next event._ A new event that no relation of the graph leaves, and whose value follows
  reads-from, keeps the graph consistent under SC and under every model whose axioms the theorem
  shows, from their form alone, to survive it. So every consistent partial run of such a model has
  a consistent next event ({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]).

# What the pool adds
%%%
tag := "ideas-what-the-pool-layer-adds"
%%%

Threads that share a memory need a meaning for their interleaved run, and a rule for what follows
when one thread has undefined behaviour while the others go on. The library `Concurrency.Pool` runs
them in a _pool_: at each step a scheduler picks a thread, which takes one atomic step, and each
event of the run is tagged with its thread. A _model of runs_, any predicate on whole runs, says
which runs are allowed.

The pool interleaves steps, but its runs can still show weak behaviour. A memory whose reads return
their cells' contents gives only interleavings, as a sequentially consistent memory does. A memory
for a weaker model leaves a read's value and source to the thread's oracle, and a model of runs
keeps the runs whose choices it allows ({ref "pool-layer-models-of-runs"}[Models of runs]);
{ref "pool-graph"}[The graph of a pool run] makes every graph model such a model of runs.

On the pool, FVM states:

- _The run._ The run that a scheduler drives ends only where some interleaving of the threads ends,
  and follows every interleaving at some scheduler
  ({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]).
- _After undefined behaviour._ Three judgements say what follows one thread's undefined behaviour
  while the others go on, and two of them approximate the third
  ({ref "ideas-undefined-behaviour"}[Undefined behaviour, from one thread to a pool]).

The chapter also covers re-orderings of runs, their replay, and barriers.

# What the pool logic adds
%%%
tag := "ideas-what-the-pool-logic-adds"
%%%

A proof about a pool cannot walk its interleavings one by one. The pool logic proves what holds in
all of them from one local triple per step of each thread. A _pool specification_ gives each
thread an assertion for each status, running, finished or blocked, and a _shared resource_, owned
by no thread, sits around every step: a lock's take and release steps move a cell out of it and
back. On it, FVM states:

- _Pool adequacy._ The _pool invariant_, which holds the shared resource and every thread's
  assertion on separate resources, holds in every configuration that any interleaving reaches from
  a start that satisfies it. So a finished thread not yet joined owns its postcondition, and no
  join or barrier fault is reached ({ref "pool-logic-adequacy-and-safety"}[Adequacy and safety]).
- _No undefined behaviour._ When every thread's error assertion is the one by kind for the
  program's own classifier, with one assertion on the defined ends for all of them, no judgement of
  the pool reports undefined behaviour from a start that satisfies the pool invariant, under
  the start's oracles, for every model of runs ({ref "pool-logic-adequacy-and-safety"}[Adequacy and
  safety], {ref "pool-logic-judgements-after-undefined-behaviour"}[Judgements after undefined
  behaviour]).

# What the graph of a pool run adds
%%%
tag := "ideas-what-the-graph-of-a-pool-run-adds"
%%%

A graph model judges graphs, and the pool gives runs: a run log of events in order, which shows
neither which accesses a step made nor which write a read takes its value from. This library reads
the graph of a pool run off the run ({ref "pool-graph"}[The graph of a pool run]). A _logging
memory_ records each operation's accesses, which the pool turns into events through its _hook_, the
function that reads a step's memory events off the memory before and after it. Each write carries
a key, and each read names the key of the write it reads from, so reads-from and the coherence
order come from the keys, not from the order of the run log. On it, FVM states:

- _Runs judged by graphs._ A re-interleaving of a run has the same graph, and a graph model is a
  model of runs, finite or infinite. On a run that ends, it is the model on the run's graph, for a
  prefix-closed model that reads only events
  ({ref "pool-graph-graph-models-as-models-of-runs"}[Graph models as models of runs]).
- _Checking at each step._ For a prefix-closed model whose well-formed consistent graphs have no
  cycle of program order, reads-from and the causal edges (orders that every run puts on some thread
  and barrier events but that carry no visibility, such as an unsynchronised spawn before its
  thread's events), a well-formed graph is consistent exactly when some order of its events,
  following program order and reads-from, passes the model's check at every step
  ({ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks]).

The chapter also follows the graph of a growing run log. A pass that computes races along a run,
which tests check and no theorem relates to a model, is the library {ref "races"}[Races along a
run].

# Undefined behaviour, from one thread to a pool
%%%
tag := "ideas-undefined-behaviour"
%%%

A language's definition leaves some runs undefined: once a run reaches _undefined behaviour_, such
as a read out of bounds, the definition promises nothing about what it does. At each layer or
library that meets it, FVM's monads stop such a run with an ordinary outcome, and the layer or
library relates that reading to the definition's, under which anything may happen; each adds what
its structure needs.

*One run.* A run's outcomes are the ways it stops without a result, other than running forever
({ref "ideas-what-the-machine-layer-adds"}[What the machine layer adds]); a language picks those
that are undefined behaviour by a predicate `isUB`. The definition's reading, the any-behaviour
reading, allows every behaviour once the run under one resolution of the internal choices reaches
such an outcome, even a behaviour without the events emitted before it: a late outcome acts back on
the past, hence the name time travel. FVM's proofs use the exception reading instead, in which the
run stops with an ordinary outcome that a postcondition excludes. The two agree on every
specification that rules out at least one behaviour ({ref "machine-layer-time-travel"}[Time
travel]).

On the semantic monad, the any-behaviour reading ranges over the internal oracle only: a program
that reaches undefined behaviour under one environment oracle may do anything under that one, not
under every one ({ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every
environment oracle]).

*Two programs.* A refinement reads a class of outcomes in the same way: a run of the source that
reaches the class admits every run of the target
({ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]). A triple of
the source whose outcome postcondition excludes the class, a safety proof, carries to every target
that refines it, under side conditions on its precondition and on the relations
({ref "choice-layer-safety-along-a-refinement"}[Safety along a refinement]), and how much a
refinement says depends on which runs the semantics sends to the class
({ref "choice-layer-the-strength-of-a-refinement"}[The strength of a refinement]).

*Errors and their kinds.* The machine's outcomes are what the memory layer and the pool call errors.
A run may also end with an error that the definition allows, such as an exit or an exhausted
resource, so the language's error classifier gives each error one of four kinds: undefined
behaviour, a defined end, an exhausted resource, or a case on which the semantics makes no claim
({ref "memory-layer-error-kinds"}[Error kinds]). A triple by error kind excludes the first and the
last, and so proves safety against the language's definition
({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]). A language that uses several
layers names its undefined behaviour in two forms: a predicate on outcomes, which time travel and
refinement both take, and its error classifier. No theorem ties the two, so a language may define
the predicate from the classifier.

*A pool of threads.* In a pool, a fault ends one thread's move, the pool's next action on it, a step
or a wake-up: the step ends in an error, or a join or a barrier operation fails. Undefined behaviour
is a fault of the undefined-behaviour kind. The language gives the kinds of the pool's faults too:
by default a failed join is undefined behaviour, and so is a failed barrier operation, except in one
case on the order of its members' arrivals and ends, on which the semantics makes no claim
({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]). A model of whole runs needs a
rule for what follows, a judgement, since an event after the fault can decide whether the model
accepts one before it.

The library `Concurrency.Pool` takes arbitrary continuation as the meaning: the faulting thread may
do anything after the fault while the others run the program. Truncation stops the run there;
letter-first, named for the letter of the language's definition, which makes the undefined behaviour
the faulting thread's alone, silences only that thread. A judgement reports undefined behaviour when
the model accepts a run with it: truncation and letter-first report only what arbitrary continuation
reports, and miss none on a model closed under prefixes
({ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]).

The pool logic proves that a program proved with error assertions by kind for its own classifier,
with one assertion on the defined ends for every thread, from a start that satisfies the pool
invariant, reports no undefined behaviour under the start's oracles, under each of these
judgements and for every model ({ref "pool-logic-adequacy-and-safety"}[Adequacy and safety],
{ref "pool-logic-judgements-after-undefined-behaviour"}[Judgements after undefined behaviour]). The
library {ref "sync-objects"}[Synchronisation objects] reports some misuses of its objects, such as
destroying a mutex that a thread holds, as undefined behaviour of the run
({ref "sync-objects-undefined-behaviour-reported"}[Undefined behaviour reported]).

# What a language supplies
%%%
tag := "ideas-what-a-language-supplies"
%%%

A language built on FVM supplies a few parameters for the pipeline, then more for each higher layer
or library whose results it wants. Each item links to where it is explained. The machine layer's
tests build a small language this way, `FVM.Tests.Core.Machine.Toy`: functions made of blocks of
register assignments, an observable tick and calls, given as a frame semantics over several monads.

*The pipeline.* These are the few parameters of the front page. With them alone, a language gets
the big step and the machine proved equal, and the rules that `vcgen` applies to its loops,
control-flow graphs and calls:

- *a monad* `m` with the type classes of the base, iteration and logic layers
  ({ref "background-what-each-layer-needs"}[What each layer needs]); every monad built from
  {name}`ReaderT`, {name}`ExceptT` and {name}`StateT` over {name}`Option` or the trace base has
  them, and a reader can hold the oracles ({ref "machine-layer-fixing-the-reader"}[Fixing the
  reader]);
- *its types*: calls `C`, frames `Fr` and results `R` ({ref "ideas-calls"}[Calls]); for a
  control-flow graph, labels `Label` and arguments `Args`
  ({ref "ideas-control-flow-graphs"}[Control-flow graphs]);
- *a frame semantics* `F : FrameSem m C Fr R` that obeys the three rules of
  {ref "ideas-calls"}[Calls].

*Proofs block by block.* The frame loop stops at every call, often inside a block, while a proof
wants assertions only where blocks start. For such proofs a language also gives a _block step_,
which runs the rest of a block with its calls inline as the callees' meanings, and proves its
_compression equation_: its big-step frame step, run on past the frames inside a block, is the
block step. The big step is then a loop over blocks; with the blocks written in the block monad, it
runs them as a control-flow graph, by {name}`FVM.runBM`
({ref "machine-layer-path-compression-and-the-proof-pipeline"}[Path compression and the proof
pipeline], {ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to end]).

*The higher layers.* Each asks for more only when the language uses its results:

- *theorems about runs* (machine layer): outcomes `ε` and a state `σ` over a base with a result
  view ({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]); for
  time travel, the predicate `isUB` on outcomes ({ref "machine-layer-time-travel"}[Time travel]);
- *the trace layer*: an event type `E`, with the trace base under the outcomes and the state, as in
  {name}`FVM.SemT`; primitives that never diverge
  ({ref "trace-layer-loop-free-primitives"}[Loop-free primitives]); for the requirements of
  activations, which activations owe progress or a return
  ({ref "trace-layer-depths-and-requirements"}[Depths and requirements]);
- *the effects and choice layers*: a state that exposes its counters ({name}`FVM.HasTicks`); for
  budgets, a high-water mark and, at each charge, a lemma that relates the charge under the budget
  to the unbounded one, with a proof that the unbounded code after it never lowers the mark
  ({ref "effects-layer-one-computation-under-two-budgets"}[One computation under two budgets]); a
  decoder that lands in the values each choice may take
  ({ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and completeness of a
  decoder]); for refinement, the class of outcomes read as any behaviour, relations on values and
  on states, and source primitives that are relocatable
  ({ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source]);
- *the memory layer*: a memory model with the laws its proofs use
  ({ref "memory-layer-the-laws"}[The laws]); a lens from the language state to the memory, and a
  map of the memory's errors into the language's
  ({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]); the specification of each
  request ({ref "memory-layer-guarded-locality"}[Guarded locality]); and, for safety, an error
  classifier that agrees with the memory's
  ({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]).

*Graphs and models.* A language that judges its runs by a graph model gives the classifiers of its
access modes, through which every model reads them
({ref "graphs-and-models-access-modes"}[Access modes]).

*The pool.* A language hands its threads over as a pool program,
{name}`FVM.Concurrency.Prog` ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
configurations]), with four parts:

- a lens from a thread's language state to the shared memory;
- the step function of a thread, which ends by going on, finishing, spawning a thread, or waiting
  on a join, a predicate on the shared memory, a barrier or a detach
  ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]); a step makes at most one
  access to the shared memory, or the language states the interleavings it loses
  ({ref "pool-layer-atomic-steps"}[Atomic steps]);
- the hook that reads memory events off the memory, if the language has any
  ({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]);
- the error classifier, which says which errors are undefined behaviour
  ({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]).

The theorems of `Concurrency.Pool` take a start configuration and a model of runs
({ref "pool-layer-models-of-runs"}[Models of runs]), and each asks for more, such as a replacement
of the steps that end in undefined behaviour for arbitrary continuation, or a criterion for
fairness. {ref "pool-layer-using-the-pool-layer"}[Using the pool] lists what each theorem takes.

*The graph of a pool run.* A language that judges its pool runs by a graph model also gives the
accesses of each memory operation ({name}`FVM.Concurrency.MemEvents`), and a key on each write and
each read ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).

FVM gives the rest: the loop operator and its laws, the big step and the machine proved equal,
rules that `vcgen` applies, the theorems about runs, refinement, a program logic for the memory,
the pool of threads with its program logic, and the judging of its runs by graph models. The
chapters of the layers and of the Concurrency libraries sum up how to use them in a table at the end
of their references, such as {ref "machine-layer-using-the-machine-layer"}[Using the machine layer];
another library's chapter does so in What it offers. The bases chapter sums up its bases
({ref "bases-using-the-bases"}[Using the bases]), and the tables of
{ref "core"}[The core] and {ref "libraries"}[Libraries] say which layer or library gives what.

```lean -show
end Ideas
```
