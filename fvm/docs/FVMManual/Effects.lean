import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The effects layer" =>
%%%
tag := "effects-layer"
%%%

A language's commands take internal choices, receive answers from outside the program, change a
state, emit events and stop with outcomes. A proof about such a language must hold however the
choices go and whatever the answers are, while an interpreter must still run a program under one
set of choices and answers. The trace layer's monad {name}`FVM.SemT` has the state, the outcomes
and the events, but nothing that resolves a choice.

The effects layer fixes one monad for all of these, the _semantic monad_ `SemM ε σ E`
({name}`FVM.SemM`): {name FVM.SemT}`SemT` with a reader around it that holds the oracles, from
which the commands read their choices, each at a counter that the state keeps
({ref "effects-layer-choices"}[Choices]). At fixed oracles a run is deterministic, so one definition
serves to execute a run, and, at every oracle, to prove it. Since languages are defined on this
monad, the layer also holds what their definitions share: a budget theory, calls into code outside
the program, and a kit for proving properties of each of their definitions.

The layer asks of the monad no new type class ({ref "effects-layer-the-classes-of-semm"}[The type
classes of `SemM`]), and of the state only {name}`FVM.HasTicks`. The later stages of the pipeline
({ref "ideas"}[The main ideas]), blocks, the fixpoint and verification conditions, work on
{name FVM.SemM}`SemM` unchanged, and the theorems of the machine and trace layers hold on it at
every oracle, through bridges that fix the oracles ({ref "bases-one-theorem-on-four-monads"}[One
theorem on four monads]). The {ref "choice-layer"}[choice] and {ref "memory-layer"}[memory] layers
build on it. Its parts:

:::table +header
*
  * part
  * what it gives
*
  * {ref "effects-layer-the-semantic-monad"}[The semantic monad]
  * the monad, its type classes, its weakest precondition, and contracts applied at a call site
*
  * {ref "effects-layer-choices"}[Choices]
  * the two oracles, read by index; computations that read them only at their counters, and the
    replay of a run from the answers it read
*
  * {ref "effects-layer-the-semantic-monad-over-the-log-base"}[The semantic monad over the log
    base]
  * a map to the log base, which carries triples proved there back
*
  * {ref "effects-layer-the-machine-at-every-oracle"}[The machine at every oracle]
  * what is new on the machine at every oracle: the assumption of the trace layer's adequacy, an
    executable run, time travel against a fixed environment, safe runs, termination, and safety
    after a setup
*
  * {ref "effects-layer-budgets"}[Budgets]
  * FVM's budget theory: one computation under a budget and unbounded
*
  * {ref "effects-layer-environment-frames"}[Environment frames]
  * calls into code outside the program
*
  * {ref "effects-layer-the-closure-kit"}[The closure kit]
  * properties proved of every definition, by a walk of its body
:::

```lean -show
namespace EffectsLayer
```

```lean
open Lean.Order Std.WP FVM
```

The {ref "effects-layer-reference"}[reference] lists every module.

# The semantic monad
%%%
tag := "effects-layer-the-semantic-monad"
%%%

A run of {name FVM.SemM}`SemM` reads the oracles, may throw an outcome, changes a state, and emits
events. This part says in which order the four effects are combined and why, which type classes the
monad has, and how its weakest precondition reads a run.

## Four effects in one monad
%%%
tag := "effects-layer-four-effects-in-one-monad"
%%%

`SemM ε σ E` is `ReaderT Orc (ExceptT ε (StateT σ (T E)))`, four effects from the outside in:

- a {name}`ReaderT` whose value `o : Orc` ({name}`FVM.Orc`) holds the two oracles, functions from
  indices to answers: one resolves the internal choices, the other gives the answers from outside
  the program ({ref "effects-layer-choices"}[Choices]);
- an {name}`ExceptT` of outcomes `ε`, the ways a run stops without a result;
- a {name}`StateT` of a state `σ`;
- the trace base `T E` ({name}`FVM.T`), which records the events of type `E`, also of a run that
  never ends ({ref "bases-the-trace-base-t"}[The trace base `T`]).

Inside the reader, `SemM ε σ E` is the trace layer's monad `SemT ε σ E`, by definition:

```lean
variable {ε σ E α : Type}

example : SemM ε σ E = ReaderT Orc (SemT ε σ E) := rfl
```

The run of `x` from the oracles `o` and the state `s`, `x.run o s` ({name}`FVM.SemM.run`), is a
value of the trace base. It is a halted run, with its events, its result (the value it returns) or
its outcome, and its final state; or the stream of events of a run that never ends. It is the run of
`ReaderT.run x o` ({name}`ReaderT.run`), the program of the trace layer's monad at those oracles
({name}`FVM.SemM.run_eq_semB`). That monad is {name}`FVM.SemB` over the trace base, so its run is
{name FVM.SemB.run}`SemB.run`. This bridge, with those of
{ref "bases-one-theorem-on-four-monads"}[One theorem on four monads], carries the theorems of the
lower layers to {name FVM.SemM}`SemM`:

```lean
example (x : SemM ε σ E α) (o : Orc) (s : σ) : x.run o s = SemB.run (ReaderT.run x o) s :=
  SemM.run_eq_semB x o s
```

The base's command, emitting an event, is lifted as `SemM.emit e` ({name}`FVM.SemM.emit`), and
`vcgen` knows its triple ({name}`FVM.SemM.emit_spec`).

## Why the oracles are in a reader
%%%
tag := "effects-layer-why-the-oracle-is-a-reader"
%%%

A reader keeps the oracles fixed by its type: the commands read its value, and no command changes
the value that the commands after it read. {name}`withReader` runs a part of a program at another
reader value, and only that part.

On {name FVM.SemM}`SemM`, an assertion reads the oracles, the state and the history (the events
emitted before the run, {ref "bases-events-histories-and-streams"}[Events, histories and
streams]): it is a predicate `Orc → σ → List E → Prop` ({name}`FVM.SemM.Assn`). _At every oracle_
means at every value `o : Orc` of the reader, both oracles at once. A triple says that its
precondition implies the weakest precondition at every oracle, state and history, as any triple
over a reader does at every reader value
({ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions]). So a
triple holds for every resolution of the internal choices and every answer from outside the
program: one proof covers them all.

```lean
example (x : SemM ε σ E α) (pre : SemM.Assn σ E) (post : α → SemM.Assn σ E)
    (Q : SemM.EPost ε σ E) :
    Triple x pre post Q ↔ ∀ o s h, pre o s h → wp x post Q o s h :=
  SemM.triple_iff x pre post Q
```

At fixed oracles the run is deterministic: running a program at chosen oracles, such as
{name}`FVM.Orc.zero`, whose two oracles answer 0 at every index, runs it under one resolution of
the internal choices and one set of environment answers. So one definition serves for proofs, at
every oracle, and for executing a run that halts, by compiled code or by an unrolling in the kernel
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]).

*Design.* Oracles kept in the state would also give every type class, but every specification would
then have to say that they do not change, and the verification conditions would grow.

## Why outcomes sit outside the state
%%%
tag := "effects-layer-why-outcomes-sit-outside-the-state"
%%%

{name FVM.SemM}`SemM` keeps the order of {name}`FVM.SemB`, which the machine layer fixes
({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]): the
{name}`ExceptT` of outcomes is outside the {name}`StateT` of the state, so a run at fixed oracles is
a value of `T E (Except ε α × σ)`. An outcome comes with the state at the throw, which the outcome
postcondition reads together with the history, and an error handler that catches an outcome
continues from that state: it does not roll the state back. Here a run sets the state, emits an
event and throws, and its value keeps all three:

```lean
example (s s' : σ) (ev : E) (e : ε) (o : Orc) :
    (set s' *> SemM.emit ev *> throw e : SemM ε σ E α).run o s = .ret [ev] (.error e, s') :=
  rfl
```

In either order of the two transformers, the trace base keeps the events emitted before the outcome.

## The type classes of `SemM`
%%%
tag := "effects-layer-the-classes-of-semm"
%%%

{name}`ReaderT`, {name}`ExceptT` and {name}`StateT` lift every type class of the trace base but the
result views, which only {name}`StateT` lifts ({ref "bases-what-a-base-is"}[What a base is]; for the
trace base, {ref "bases-the-classes-of-t"}[The type classes of `T`]). So instance search finds on
{name FVM.SemM}`SemM` every type class of
{ref "background-what-each-layer-needs"}[What each layer needs] but the result views:

```lean
example : BindAdm (SemM ε σ E) := inferInstance

example : WPMonad (SemM ε σ E) (SemM.Assn σ E) (SemM.EPost ε σ E) := inferInstance
```

A theorem that reads a run through a result view still applies, at fixed oracles
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]).

## Weakest preconditions on `SemM`
%%%
tag := "effects-layer-weakest-preconditions-on-semm"
%%%

The exception postcondition of a triple on {name FVM.SemM}`SemM` is a pair ({name}`FVM.SemM.EPost`):
an outcome postcondition `EU` (an assertion on an outcome, its state and the history) and a
divergence postcondition `D` of the trace base. Neither reads the oracles: the reader adds its value
to the precondition and the postcondition only
({ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions]). A
weakest precondition is a case on the run at fixed oracles and state ({name}`FVM.SemM.wp_eq`), read
as on the trace layer's monad ({ref "trace-layer-the-monad-semt"}[The monad `SemT`]), with a
postcondition that also reads the oracles:

```lean
example (x : SemM ε σ E α) (post : α → SemM.Assn σ E) (EU : ε → σ → List E → Prop)
    (D : DivPost E) (o : Orc) (s : σ) (h : List E) :
    wp x post (EU, D) o s h = match x.run o s with
      | .ret l (.ok a, s') => post a o s' (h ++ l)
      | .ret l (.error e, s') => EU e s' (h ++ l)
      | .div t => D (Str.prepend h t) :=
  SemM.wp_eq x post EU D o s h
```

A triple is admissible, and so provable by fixpoint induction, when its divergence postcondition is
admissible after every history that the precondition allows ({name}`FVM.SemM.adm_triple`). The
bases chapter says which divergence postconditions of the trace base are admissible
({ref "bases-admissibility-decides-the-proof-method"}[Admissibility decides the proof
method]).

The divergence postcondition {name FVM.DivPost.always}`DivPost.always` `G` asks an event predicate
`G` only of runs that never end
({ref "bases-four-divergence-postconditions"}[Four divergence postconditions]). To ask `G` of every
event of every run, take {name}`FVM.SemM.safePost` as the postcondition and
{name}`FVM.SemM.safeEPost` as the exception postcondition: they ask `G` of the final history of a
run that halts, with a result or an outcome, and {name FVM.SemM.safeEPost}`safeEPost` takes
`DivPost.always G` as the divergence postcondition ({name}`FVM.SemM.wp_safe_iff`). That theorem
reads a halted run through {name Lean.Order.pushExcept}`pushExcept`, which applies the
postcondition to a result and the outcome postcondition to an outcome.

## Contracts at a call site
%%%
tag := "effects-layer-contracts-at-a-call-site"
%%%

A function's contract is proved once and applied at every call
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]). At a call
site, `vcgen` wants it as a transformer-style specification, with a precondition for every
postcondition of the caller ({ref "logic-layer-specifications-read-off-an-equation"}[Specifications
read off an equation]). On {name FVM.SemM}`SemM`, a contract that pins the result to a value `v` and
guarantees a fact `Inv` of the final state gives one ({name}`FVM.SemM.spec_of_contract`). Its
precondition is the contract's, together with the caller's postcondition at `v` from every state
that satisfies `Inv`. `vcgen` splits that meet, leaves the contract's precondition as the call's
verification condition, and goes on with the caller at the literal result `v`, without unfolding
the callee.

The relational form takes a contract stated for every start state `s₀`, a ghost, whose
postcondition relates the final state to `s₀` by `Rel` ({name}`FVM.SemM.spec_of_contract_rel`).
The caller then goes on from every state related to its own, so its facts about the state survive
the call when `Rel` says what the callee keeps:

```lean
example {x : SemM ε σ E α} {P : SemM.Assn σ E} {v : α} {Rel : σ → σ → Prop}
    {EUc : ε → σ → List E → Prop} {Dc : DivPost E}
    (h : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h) (fun r _ s _ => r = v ∧ Rel s₀ s)
      (EUc, Dc))
    (Q : α → SemM.Assn σ E) (EU : ε → σ → List E → Prop) (D : DivPost E)
    (hE : ∀ e s t, EUc e s t → EU e s t) (hD : ∀ t, Dc t → D t) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', Rel s s' → Q v o s' h') Q (EU, D) :=
  SemM.spec_of_contract_rel h Q EU D hE hD
```

Both forms take the callee's exception postcondition `(EUc, Dc)` apart from the caller's
`(EU, D)`: each outcome that the callee allows must be one that the caller allows, and so must its
divergence. So a total contract serves a partial-correctness caller, and a total contract that
allows no outcome serves every caller.

Two contracts of one program from the same precondition also constrain each other: a total contract
that allows no outcome and pins the result settles, at that result, every other contract's claim
about the result. And the logic layer's rule for a graph from its entry holds with its side
condition discharged ({ref "effects-layer-fvmeffectscontracts"}[the reference states both]).

# Choices
%%%
tag := "effects-layer-choices"
%%%

A command of {name FVM.SemM}`SemM` that takes an internal choice, or receives an answer from outside
the program, reads one of the oracles. This part says which oracle, and at which index.

## Internal choices and environment answers
%%%
tag := "effects-layer-internal-choices-and-environment-answers"
%%%

An oracle ({name}`FVM.Oracle`) has type `Nat → Nat`. The reader of {name FVM.SemM}`SemM` holds two,
the oracles `o : Orc`:

- the _internal oracle_ `o.int` resolves the internal choices
  ({ref "ideas-what-the-effects-and-choice-layers-add"}[What the effects and choice layers add]):
  one internal oracle, a whole function from indices to answers, resolves every internal choice
  of a run at once;
- the _environment oracle_ `o.env` gives the _environment answers_, the values that a run receives
  from outside the program, such as the result of a call whose callee the semantics does not
  define.

A choice's _kind_, a {name}`FVM.ChoiceKind`, {name FVM.ChoiceKind.int}`.int` or
{name FVM.ChoiceKind.env}`.env`, says which oracle it reads: `o.get k` ({name}`FVM.Orc.get`) is the
oracle of kind `k`, `o.int` or `o.env`. A triple holds at every oracle
({ref "effects-layer-why-the-oracle-is-a-reader"}[Why the oracles are in a reader]), so for a triple
both oracles are universally quantified, and the split changes nothing. It matters where the two
oracles are quantified apart: the any-behaviour reading ranges over the internal oracle with the
environment oracle fixed ({ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every
environment oracle]), and the two programs that a refinement compares share the environment oracle,
while each resolves its internal choices its own way. The environment oracle is fixed for the whole
run, so an environment answer cannot react to the events emitted before it is read, and a
refinement does not see when it is read relative to them
({ref "choice-layer-two-oracles-in-a-refinement"}[Two oracles in a refinement]).

## Reading an oracle by index
%%%
tag := "effects-layer-reading-an-oracle-by-index"
%%%

The state holds a _counter_ for each oracle, the next index to read, in a value of type
{name}`FVM.Ticks`, which it exposes through the type class {name}`FVM.HasTicks`: a way to read all
the counters and to replace them, with three laws, so that the rest of the state is the language's
own; `tick s k` is the counter of kind `k` in the state `s`. No command changes the oracles that
the commands after it read, so they sit in the reader; the counters change at every choice, so they
sit in the state.

`choose k` ({name}`FVM.choose`) reads the oracle of kind `k` at its counter, `o.get k (tick s k)`,
and advances that counter by one ({name}`FVM.HasTicks.bump`). So a run that reads the oracles only
through {name FVM.choose}`choose`, and changes the counters only through it, reads each oracle in
order, one index per choice.

Here a state holds a field of its own beside its counters, and {name}`FVM.chooseInt` and
{name}`FVM.chooseEnv` are {name FVM.choose}`choose` at each kind. From counters at 0, an internal
choice, an environment answer and a second internal choice read `o.int 0`, `o.env 0` and `o.int 1`,
and leave the counters at `⟨2, 1⟩` and the rest of the state as it was:

```lean
structure St where
  mem : Nat → Nat
  ticks : Ticks

instance : HasTicks St where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

example (o : Orc) (m : Nat → Nat) :
    ((do let a ← chooseInt; let b ← chooseEnv; let c ← chooseInt; pure (a, b, c)) :
      SemM ε St E (Nat × Nat × Nat)).run o ⟨m, {}⟩ =
      .ret [] (.ok (o.int 0, o.env 0, o.int 1), ⟨m, ⟨2, 1⟩⟩) := rfl
```

The other commands of FVM that read an oracle are those of the choice layer
({ref "choice-layer-decoders"}[Decoders]). The triple of {name FVM.choose}`choose`, which `vcgen`
applies, gives the answer at the counter ({name}`FVM.choose_spec`). It holds over any base monad
`m` that has a weakest precondition, so that it serves both {name FVM.SemM}`SemM`, over the trace
base, and {name FVM.LogM}`LogM`, over the log base
({ref "effects-layer-the-semantic-monad-over-the-log-base"}[The semantic monad over the log base]):

```lean -show
section Choose
```

```lean
variable [HasTicks σ] {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred]
  [Assertion EPred] [WPMonad m Pred EPred]

example (k : ChoiceKind) (post : Nat → Orc → σ → Pred) (epost : (ε → σ → Pred) × EPred) :
    Triple (choose k : ReaderT Orc (ExceptT ε (StateT σ m)) Nat)
      (fun o s => post (o.get k (HasTicks.tick s k)) o (HasTicks.bump s k)) post epost :=
  choose_spec k post epost
```

A choice of one kind leaves the counter of the other kind as it was. So an internal choice and an
environment answer read the same answers in either order, and leave the same state
({name}`FVM.HasTicks.bump_comm`): the two orders give the same run at every oracle.

```lean
example (s : σ) (k k' : ChoiceKind) :
    HasTicks.bump (HasTicks.bump s k) k' = HasTicks.bump (HasTicks.bump s k') k :=
  HasTicks.bump_comm s k k'
```

```lean -show
end Choose
```

*Design.* A choice is known by its index in the run, not by its place in the program, so that an
oracle stays a plain function of a number, the same for every language and every program: in a run
started at counter 0 that changes the counters only through {name FVM.choose}`choose`, the internal
choices read the indices 0, 1, 2 and so on, in turn. So a program that takes one more internal
choice, unused, reads every later internal answer one index later, and is not equal to the program
without it. The choice layer says how a refinement still relates the two programs
({ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source]).

A program may also read other indices, through {name MonadReader.read}`read`, {name}`withReader`
or a rewrite of the counters. The same side condition limits such reads of the internal oracle.

{name FVM.choose}`choose` is a function on the fixed transformers
`ReaderT Orc (ExceptT ε (StateT σ m))`, not a method of a type class of monads: a method would hide
which index of which oracle a choice reads, and specifications and refinement must say it.

## Reading the oracles only at the counters
%%%
tag := "effects-layer-reading-the-oracles-only-at-the-counters"
%%%

Some runs are taken apart and put back together: the library `Concurrency.Pool` moves a thread's
steps among other threads' steps, and splices the oracles that each step read into one
({ref "pool-layer-oracles-read-at-a-threads-own-counters"}[Oracles read at a thread's own
counters]). That is sound only if a step reads its oracles at the indices its counters cover, and
not at an index it computes itself. The effects layer states this of one computation, so that it can
be proved piece by piece.

A computation `x` _reads its oracles at its counters_ from a state `s` ({name}`FVM.TickReadAt`)
when every run of `x` from `s` that ends, in a state `s₁`, moves no counter back, and is the same
run at any oracles that agree with its own, for each kind `k`, at the indices from `tick s k` up to
but not including `tick s₁ k`: the indices its counters pass over, one range per kind. Only runs
that end are spliced and replayed, so the property asks nothing of the others.
{name}`FVM.TickRead` asks it from every state; it is what `Concurrency.Pool` asks of each step of a
program, beside keeping the counters out of the shared memory
({name}`FVM.Concurrency.Prog.TickLocal`).

{name FVM.choose}`choose` has the property ({name}`FVM.TickReadAt.choose`), and so do returning a
value, throwing, emitting, reading the state, and a {name MonadStateOf.set}`set` or {name}`modify`
that moves no counter back. Bind and handlers keep it, and, since its form from every state is
closed ({ref "effects-layer-closed-properties"}[Closed properties]), so do `for` loops over a list,
an array or a range, {name}`List.mapM` and {name}`List.foldlM`
({ref "effects-layer-fvmeffectstickread"}[the reference lists the rules]). A computation that reads
the oracles itself, through {name MonadReader.read}`read`, at an index no counter covers, and uses
the answer, does not have it. Two choices, an internal choice and then an environment answer, read
at their counters:

```lean -show
section TickReadEx
```

```lean
example [HasTicks σ] :
    TickRead ((do let n ← chooseInt; let m ← chooseEnv; pure (n + m)) : SemM ε σ E Nat) :=
  TickRead.bind (fun s => TickReadAt.choose .int s) fun _ =>
    TickRead.bind (fun s => TickReadAt.choose .env s) fun _ => TickRead.pure _
```

```lean -show
end TickReadEx
```

Notice that the proof follows the program's shape, one lemma per command.

A step proved piece by piece may also need a fact about what it returns, carried through its pieces.
`Rets P x` ({name}`FVM.Rets`) says that every value a halting run of `x` returns satisfies `P`,
at every oracle and state. The library {ref "sync-objects"}[Synchronisation objects] proves both
properties of each step of its objects, what it returns and its reading at the counters
({ref "sync-objects-a-blocking-call-between-its-steps"}[A blocking call between its steps]).

## Replaying a run
%%%
tag := "effects-layer-replaying-a-run"
%%%

A run at fixed oracles is deterministic, so a program run once at some oracles can be run again
from the answers it read. A language's differential test does so: it records those answers and
repeats the run at oracles that give them back. The _replay_ of the oracles `o` up to the counters
`t`, `o.replay t` ({name}`FVM.Orc.replay`), answers as `o` at the indices less than `t`, and zero
from `t` on. Its answers are two lists, one per oracle, the record of `o` up to `t`
({name}`FVM.Orc.record`).

A run of a program that reads its oracles at its counters depends on its oracles only at the
indices from its start counters up to its end counters. So a halted run of it is the same run at
the replay of its oracles up to the counters it ends with ({name}`FVM.TickReadAt.replay`):

```lean
example [HasTicks σ] {x : SemM ε σ E α} {s s₁ : σ} (hx : TickReadAt x s) {o : Orc}
    {l : List E} {r : Except ε α} (h : x.run o s = .ret l (r, s₁)) :
    x.run (o.replay (HasTicks.ticks s₁)) s = .ret l (r, s₁) :=
  hx.replay h
```

The same holds at the oracles of any two lists that agree with the run's oracles from its start
counters up to its end counters ({name}`FVM.TickReadAt.ofList`, with {name}`FVM.Orc.ofList`, which
answers from two lists and zero past their ends). The lists are read in order: the `j`-th choice of
a kind reads that kind's oracle at its counter plus `j` ({name}`FVM.Orc.reads_eq`,
{name}`FVM.SemM.run_mapM_choose`). So from counters at 0, at the oracles of two lists, as many
internal choices as the first list has entries return that list
({name}`FVM.SemM.run_replicate_chooseInt_ofList`), and a sequence of choices reads at the replay the
answers it read ({name}`FVM.Orc.reads_replay`). A program that reads an oracle through
{name MonadReader.read}`read`, at an index no counter covers, may read an answer that its record
does not keep. The library `Concurrency.Pool` replays a pool run from the answers of each thread in
the same way ({ref "pool-layer-replaying-a-run"}[Replaying a run]).

A differential test replays long runs, and an answer read from a list by its index walks the list
up to that index, so that a replay of `n` answers would take time quadratic in `n`. Compiled code
therefore reads the lists of {name FVM.Orc.ofList}`Orc.ofList` through arrays, made once. The
`@[csimp]` lemma {name}`FVM.Orc.ofList_eq_ofListArray` has it run {name}`FVM.Orc.ofListArray`
wherever a definition compiled after it calls {name FVM.Orc.ofList}`ofList`,
{name FVM.Orc.replay}`Orc.replay` included, so that a replay of `n` answers takes time linear in
`n`; proofs keep the lists ({ref "building-a-language-running-fast"}[Running fast] says what a
`@[csimp]` lemma does).

# The semantic monad over the log base
%%%
tag := "effects-layer-the-semantic-monad-over-the-log-base"
%%%

The log base {name}`FVM.LogBase` `E` keeps the events of a run that halts in its state, the log, and
loses those of a run that never ends ({ref "bases-the-log-base"}[The log base]). Over it, a run that
never ends is {name Option.none}`none`, and the divergence postcondition is the base's component of
the exception postcondition ({ref "background-exception-postconditions"}[Exception postconditions]):
a property of {name}`Unit`, which reads neither a stream nor the log. A triple proved over the log
base carries back to {name FVM.SemM}`SemM` as the triple whose divergence postcondition ignores the
trace ({ref "effects-layer-triples-through-the-erasure"}[Triples through the erasure]).

## The monad `LogM` and the erasure
%%%
tag := "effects-layer-the-monad-logm-and-the-erasure"
%%%

`LogM ε σ E` ({name}`FVM.LogM`) is the semantic monad over the log base,
`ReaderT Orc (SemB ε σ (LogBase E))`, where emitting an event appends it to the log
({name}`FVM.LogM.emit`). The _erasure_ `SemM.erase` ({name}`FVM.SemM.erase`) maps
{name FVM.SemM}`SemM` to it: at every oracle and state, it is the trace base's erasure, which
forgets the stream of a run that never ends.

The erasure is an iteration morphism ({ref "base-layer-changing-the-monad-under-a-loop"}[Changing
the monad under a loop]): the trace base's, lifted through the three transformers
({name}`FVM.SemM.erase_iterMorph`). So it commutes with loops, hence with the machine, which is a
loop ({name}`FVM.SemM.runM_erase`), and with the big step, which equals the machine: the erased big
step of `F` is the big step of `F.erase` ({name}`FVM.FrameSem.erase`), `F` with each primitive
erased ({name}`FVM.SemM.callBig_erase`):

```lean
example {S R : Type} (step : S → SemM ε σ E (S ⊕ R)) (s : S) :
    SemM.erase (iter step s) = iter (fun s => SemM.erase (step s)) s :=
  SemM.erase_iter step s

example {C Fr R : Type} (F : FrameSem (SemM ε σ E) C Fr R) (c : C) :
    SemM.erase (callBig F c) = callBig F.erase c :=
  SemM.callBig_erase F c
```

Simplification lemmas map {name Pure.pure}`pure`, bind, {name MonadReader.read}`read`, the state
and exception commands, {name FVM.choose}`choose` and {name FVM.SemM.emit}`emit` to their
counterparts on {name FVM.LogM}`LogM`. So `simp` computes the erasure of a program built from them,
and {name}`FVM.SemM.erase_iter` computes that of a loop. An erased run gives
{name Option.none}`none` exactly when the run never ends ({name}`FVM.SemM.erase_eq_none_iff`).

## Triples through the erasure
%%%
tag := "effects-layer-triples-through-the-erasure"
%%%

The assertions of {name FVM.LogM}`LogM` and {name FVM.SemM}`SemM` have the same type: the list of
events that they read is the log so far on the log base, and the history on the trace base.
{name FVM.LogM}`LogM` puts the outcomes outside the state, as {name FVM.SemM}`SemM` does
({ref "effects-layer-why-outcomes-sit-outside-the-state"}[Why outcomes sit outside the state]), so
their outcome postconditions have the same type too, and read the state at the throw. Only the
divergence postcondition differs: on the log base a property of {name}`Unit`, which reads nothing
of the run; on the trace base a property of the whole trace, the history followed by the stream. A
triple about the erased program over {name FVM.LogM}`LogM` is the triple about the program over
{name FVM.SemM}`SemM` whose divergence postcondition ignores the trace
({name}`FVM.SemM.triple_erase_iff`). So a proof done over the log base serves for
{name FVM.SemM}`SemM`, for instance that of a block written over the log base, once `simp` shows
that it is the erasure of the block over {name FVM.SemM}`SemM` (the test module
`FVM.Tests.Core.Effects.Erase` does so):

```lean
example (x : SemM ε σ E α) (pre : SemM.Assn σ E) (post : α → SemM.Assn σ E)
    (EU : ε → σ → List E → Prop) (D : Unit → Prop) :
    Triple (SemM.erase x) pre post (EU, D) ↔ Triple x pre post (EU, fun _ => D ()) :=
  SemM.triple_erase_iff x pre post EU D
```

A proof goes through the log base for two reasons. One is reuse: a program and its proof written
over the log base carry over to {name FVM.SemM}`SemM` in this way. The other is a guarantee by
type: over the log base the divergence postcondition is a property of {name}`Unit`, so a proof there
cannot read the stream of a run that never ends.

The log base does not make a proof easier. `vcgen` applies on {name FVM.SemM}`SemM` with the same
assertions. For a divergence postcondition that ignores the trace, the side condition `divOK` of
fixpoint induction ({ref "logic-layer-admissible-triples"}[Admissible triples]) says the same on
both monads: on the log base, `D ()` wherever the precondition holds; on the trace base, that the
constant `fun _ => D ()` be admissible on streams wherever the precondition holds, which is true
exactly when `D ()` is. Nor is the log base needed to execute a run: a run of {name FVM.SemM}`SemM`
at fixed oracles executes too
({ref "effects-layer-why-the-oracle-is-a-reader"}[Why the oracles are in a reader]).

*Limits.* Partial and total correctness carry over, since their divergence postconditions are
constant; eventful divergence, and an event predicate on every event of every run
({name}`FVM.SemM.safeEPost`), read the stream and do not.

# The machine at every oracle
%%%
tag := "effects-layer-the-machine-at-every-oracle"
%%%

The theorems of the machine and trace layers on adequacy, bounded checks and time travel hold on
{name FVM.SemM}`SemM` at every oracle, that is, at every value `o : Orc`, both oracles at once:
fix the oracles, then apply the lower theorem
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]). The layer does not state
them again. This part gives what is new on {name FVM.SemM}`SemM`: the assumption of adequacy at
every oracle, an executable run, the any-behaviour reading of time travel, which
compares the runs at different internal oracles and so fixes only the environment oracle
({ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every environment oracle]), and
safe runs, which ask the machine's run from a configuration to meet the language's requirements at
every oracle ({ref "effects-layer-safe-runs"}[Safe runs]), and termination, which asks it to end,
and not with an outcome that is an error ({ref "effects-layer-proving-termination"}[Proving
termination]).

## Primitives that never diverge at every oracle
%%%
tag := "effects-layer-primitives-that-never-diverge-at-every-oracle"
%%%

The machine over the trace base is the run of an event step when the primitives never diverge
({ref "trace-layer-loop-free-primitives"}[Loop-free primitives]). On {name FVM.SemM}`SemM` the
assumption is {name}`FVM.FrameSem.PrimsNoDivAll`: at every oracle and from every state, the run of
no primitive diverges. It is the trace layer's assumption at every oracle:

```lean
variable {C Fr R : Type} (F : FrameSem (SemM ε σ E) C Fr R)

example : F.PrimsNoDivAll ↔ ∀ o, (F.at o).PrimsNoDiv :=
  FrameSem.primsNoDivAll_iff
```

So, at every oracle `o`, the trace layer's adequacy theorems apply to `F.at o`, whose event step is
the machine's event step at `o`, `SemM.machineStep F o` ({name}`FVM.SemM.machineStep`). The
assumption cannot be left out, as the trace layer's tests show.

Each field of the assumption is {name}`FVM.SemM.NoDiv` of a primitive at an oracle. A language
proves it by one walk of each primitive's body (`semwalk`,
{ref "effects-layer-the-closure-kit"}[The closure kit]), rather than with one total triple per
primitive as on the trace base, for three reasons:

- the walk proves exactly what adequacy asks, so the language writes no assertion: a total triple
  needs a precondition that holds in every state and a postcondition that adequacy never reads;
- a loop over a list or an array inside a primitive needs no invariant: the walk's rules for
  those loops follow from {name Pure.pure}`pure` and bind, where a total triple needs an invariant
  for each loop;
- the lemma of each primitive, registered, ends the walks of the definitions that use it, and the
  same walk can prove the other properties of the closure kit at once.

A primitive with a loop that only a measure bounds is a leaf the walk leaves open. A total triple
of that loop closes it, through the trace layer's {name}`FVM.SemT.noDiv_of_triple` at each oracle
({name}`ReaderT.triple_run_iff`, {name}`FVM.SemM.noDiv_iff`).

## The executable run
%%%
tag := "effects-layer-the-executable-run"
%%%

An interpreter of a language runs a program from its start to its end at chosen oracles, for a
bounded number of steps. The trace layer gives the loop for it, a driver whose recursive call is a
tail call ({ref "trace-layer-an-executable-driver"}[An executable driver]).
{name}`FVM.Exec.runCall` runs a frame semantics in that driver, at fixed oracles: first a setup
computation from a start state, which computes the first call (the program's initialisation and
the construction of its arguments, say), then the machine from that call, above a stack `st` of
suspended frames, for at most `fuel` steps. An observer `tap` folds each step into an accumulator
of the language's choosing, from a summary `π` of each configuration taken before its step. An
outcome of the setup ends the run, and a setup that diverges is reported as
{name FVM.Exec.Halt.stuck}`stuck`.

A finished run is the semantics' run at the same oracles: the setup, then the machine from the call
it returns ({name}`FVM.Exec.runCall_done`). So what an interpreter built on it reports for a run
that finished within its fuel is what the semantics says:

```lean
example {O P : Type} (st : List Fr) (setup : SemM ε σ E C) (o : Orc) (s₀ : σ)
    (π : MState C Fr R × σ → P) (tap : O → P → List E → O) (fuel : Nat) (o₀ o' : O)
    (out : Array E) (y : Except ε R × σ)
    (h : Exec.runCall F st setup o s₀ π tap fuel o₀ = (.done out y, o')) :
    (setup >>= fun c => runM F (.call c st)).run o s₀ = .ret out.toList y :=
  Exec.runCall_done F st setup o s₀ π tap fuel o₀ o' out y h
```


## Time travel at every environment oracle
%%%
tag := "effects-layer-time-travel-at-every-oracle"
%%%

On {name FVM.SemM}`SemM`, the any-behaviour reading of {ref "machine-layer-time-travel"}[Time
travel] ranges over the internal oracle only, with the environment oracle fixed.
`SemM.behAny isUB x env s` ({name}`FVM.SemM.behAny`) is the set of behaviours of `x` in this
reading, from the state `s` under the environment oracle `env : Oracle`, a single oracle rather than
a pair `Orc`. It holds
every behaviour if, for some internal oracle `int`, the run at the oracles `⟨int, env⟩` reaches an
outcome of the class of outcomes that `isUB` picks ({name}`FVM.SemM.ReachesUB`), and otherwise the
behaviours of the runs. A program that reaches the class under one environment oracle may thus do
anything under that one, not under every one.

So here the two oracles are quantified apart: the internal oracle existentially, inside the set of
behaviours {name}`FVM.SemM.behAny`, and the environment oracle universally, outside it. The lift of
a lower theorem fixes both at once
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]), so this reading is stated on
{name FVM.SemM}`SemM` itself. Quantified
so, the any-behaviour reading still agrees with the exception reading at every `o : Orc`, as in
{ref "machine-layer-time-travel"}[Time travel]. The behaviours it allows under every environment
oracle meet a non-trivial specification `Q` of runs exactly when, at every `o : Orc`, the run meets
`Q` and does not reach the class ({name}`FVM.SemM.behAny_iff_exc`):

```lean
example (isUB : ε → Prop) (x : SemM ε σ E α) (s : σ) (Q : T E (Except ε α × σ) → Prop)
    (hQ : ∃ b, ¬ Q b) :
    (∀ env b, SemM.behAny isUB x env s b → Q b) ↔
      ∀ o, ¬ SemM.ReachesUB isUB x o s ∧ Q (x.run o s) :=
  SemM.behAny_iff_exc isUB x s Q hQ
```

The same holds of a specification read off by a weakest precondition, with the class excluded from
the outcome postcondition ({name}`FVM.SemM.behAny_iff_wp`). The behaviour sets of the choice layer
fix the environment oracle in the same way
({ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour]).

*Limits.* The limit of {ref "machine-layer-time-travel"}[Time travel] holds unchanged:
{name}`FVM.SemM.ReachesUB` sees outcomes only.

## Safe runs
%%%
tag := "effects-layer-safe-runs"
%%%

A language's safety claim about a program covers every run of it, at every oracle, and asks three
things: no run ends with an outcome that the language counts as an error, such as undefined
behaviour; no activation that owes progress diverges silently, in the part of it that the
requirement binds, without a step that the language counts as progress, if it counts any; and
every activation that owes a return returns
({ref "trace-layer-activations-that-owe-progress"}[Requirements of activations]). A triple on the
big step can state the first, but not the other two: the big step has no activations. They are read
on the machine's step sequence, per depth, the number of frames of a configuration
({ref "trace-layer-depths-and-requirements"}[Depths and requirements]).

A _safe run_ ({name}`FVM.SafeRun`) takes the language's four parameters: `bad e`, whether the
outcome `e` is an error; `owes k x` and `owesReturn k x`, whether the activation at depth `k` of
the configuration `x` owes progress, and a return; and `leaves r`, whether the end `r` of a run,
such as an exit, leaves live activations behind without their returning. A language may set the
two requirements by attributes of a function's declaration, and count a call to exit as an end
that leaves. Three more parameters are optional, each with a default:

- `prog x`, whether the step from `x` counts as progress though it emits nothing; by default no
  step does;
- `stay k x y`, whether the requirement owed at `x` by the activation at depth `k` still binds at
  `y`, the requirement's _region_
  ({ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation]); by
  default the whole activation, until it returns;
- `exempt k x`, whether the activation at depth `k` of `x` may run forever, so that its never
  returning excuses its direct caller ({ref "trace-layer-excuses"}[Excuses]); by default exactly
  when it owes no progress.

At every oracle `o`, on the step sequence `SemM.machineStep F o` from a configuration `x₀`, a safe
run

- never halts with an outcome `e` that `bad e` picks;
- has no quiet divergence of an activation that owes progress in the region of that requirement
  ({name}`FVM.TStep.ActQuietDivIn`): a silent divergence of it ({name}`FVM.TStep.ActSilentDiv`) that
  never leaves the region and in which no state reached takes a step of `prog`, so any silent
  divergence under the defaults. Only an activation that `exempt` picks excuses its caller;
- has no activation that owes a return and does not return ({name}`FVM.TStep.ActNoReturn`): the
  run never comes back under its depth, or ends while it is live with an end that `leaves` picks.

*Steps that count as progress.* A language whose own safety claim counts some steps that emit
nothing as progress, such as an access through which another thread may synchronise with this one,
passes them as `prog`, so that its claim can be equivalent to a safe run rather than only implied
by one. Under the default, a loop that spins on such a step in an activation that owes progress
diverges silently, so the run is not safe, though the language's claim may accept it. The more
steps count, the weaker the requirement ({name}`FVM.SafeRun.mono_prog`); under the default, the
requirement is that no activation that owes progress diverges silently
({name}`FVM.safeRun_prog_default_iff`).

*The region and the exemption.* A language that requires progress of a loop, rather than of the
whole function, passes the loop as the region of that requirement, so that a run that leaves the
loop and comes back forever, silently, is safe: each execution of the loop ended. A language whose
callees excuse their caller otherwise than by owing no progress passes its own `exempt`. In one, no
callee excuses its caller, and `exempt` holds of none. In another, loops owe progress in functions
that do not, and such a function excuses its caller even while it runs one of those loops, where it
owes progress, so the default would not exempt it. The narrower the region and the more
activations are exempt, the weaker the claim ({name}`FVM.SafeRun.mono_stay`,
{name}`FVM.SafeRun.mono_exempt`). Under the defaults of both, a safe run is the one with
{name FVM.TStep.ActQuietDiv}`ActQuietDiv` in place of
{name FVM.TStep.ActQuietDivIn}`ActQuietDivIn` ({name}`FVM.safeRun_default_iff`).

The definition reads the step sequence, while a proof about a program is a triple on its big step.
With primitives that never diverge, two theorems take one weakest precondition of the call, at
every oracle, to a safe run of the machine from that call on the empty stack, whichever steps count
as progress:

- _total correctness_, {name}`FVM.SafeRun.of_wp_total`: a `wp` with the divergence postcondition
  {name FVM.DivPost.total}`DivPost.total` makes the run halt. Its outcome postcondition excludes the
  bad outcomes and the outcomes that leave, and no normal end leaves (`hok`), so the run halts with
  neither, and no activation diverges or fails to return;
- _no silent divergence_, {name}`FVM.SafeRun.of_wp`: a `wp` with the divergence postcondition
  {name FVM.DivPost.eventful}`DivPost.eventful`, whose outcome postcondition excludes the bad
  outcomes, rules out a silent divergence of the run, which a silent divergence of any activation
  would be. A run that emits forever meets it without returning, so this route takes the return
  requirement as a hypothesis of its own, the absence of {name}`FVM.TStep.ActNoReturn` at every
  oracle.

The first route, from the `wp` at every oracle `o`, with the empty history `[]`:

```lean
example {bad : ε → Prop} {owes owesReturn : Nat → MState C Fr R × σ → Bool}
    {leaves : Except ε R × σ → Prop} (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ}
    {EU : ε → σ → List E → Prop} (hEU : ∀ e s t, EU e s t → ¬ bad e ∧ ¬ leaves (.error e, s))
    (hok : ∀ r s, ¬ leaves (.ok r, s))
    (h : ∀ o, wp (callBig F c) (fun _ _ _ _ => True) (EU, DivPost.total) o s₀ []) :
    SafeRun F bad owes owesReturn leaves (.call c [], s₀) :=
  SafeRun.of_wp_total hF hEU hok h
```

Its hypotheses do not mention `owes`, `owesReturn` or the optional parameters: a run that halts
with an end that leaves nothing meets every requirement, whichever activations owe what, whatever
the regions, and whichever steps count and activations excuse.

*Design.* The excuse is read in its direct form, where only a direct callee's never returning
excuses its caller, the stricter of the two readings: a run safe under it is safe under the
transitive reading, where any deeper exempt activation excuses, too
({name}`FVM.TStep.ActSilentDiv.of_transitive`). By default an activation is exempt exactly when it
owes no progress, for a language in which an activation free of the progress requirement may run
forever and so excuses its caller. The trace layer's third case, an activation that owes nothing
and excuses no caller, then does not arise; a language that needs it passes its own `exempt`. The
default region, the whole activation, makes the strongest claim, and the right one for a
requirement on a function.

The second route asks the absence of silent divergence of the whole run, not of each activation:
that is a `wp` on the big step, which the measure rule proves on the machine's event step at each
oracle, one triple per step
({ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps]), and it
implies the per-activation property.

*Limits.*
- The total route needs every run to end, so a program meant to run forever, such as a server,
  takes the second route and proves its return requirement apart, per activation
  ({name}`FVM.TStep.not_actNoReturn_of_returns`).
- Neither route uses the excuse, `prog` or the regions: both rule out every silent divergence of
  the run. A program that is safe only because an exempt activation waits forever silently proves
  its progress requirement on the step sequence, by the per-activation rule
  ({ref "trace-layer-the-per-activation-rule"}[The per-activation rule]); one that is safe only
  because a silent loop takes steps of `prog`, or leaves the region of a requirement and comes
  back, proves it on the step sequence too.

## Proving termination
%%%
tag := "effects-layer-proving-termination"
%%%

A language's claim that a program terminates asks that every run of it end, and not with an outcome
that the language counts as an error, however its choices go. A safe run does not say it: a run
that never ends, such as a server's, may be safe. A total-correctness triple says it of the big
step, which shows no run. The judgement {name}`FVM.Terminates` states it on the machine.

`Terminates F bad x₀` asks, at every oracle `o`, that the step sequence of `SemM.machineStep F o`
from the configuration and state `x₀` terminate
({ref "trace-layer-terminating-step-sequences"}[Terminating step sequences]): that it halt, with a
value, or with an outcome that `bad` does not pick. At fixed oracles the run is deterministic, so
the quantifier over the oracles is what makes the claim hold for every choice the program makes and
every answer its environment gives.

*Which ends are bad.* The predicate `bad` is the language's, and reads outcomes only: a run that
ends with a value always ends well. Undefined behaviour and the constructs the semantics makes no
claim about belong in it, and so does the exhaustion of a finite resource, such as memory, a stack
or a budget. Otherwise a loop that allocates on every round would terminate, by running out of
memory: the outcome would stand in for the divergence that the claim rules out. An end that the
language defines, such as an exit, may count as good, since it ends the run.

*Its relation to the other judgements.* Three theorems place it among them:

- from a call on the empty stack, it is exactly a total-correctness weakest precondition of the big
  step at every oracle, whose outcome postcondition is `¬ bad e` and whose divergence postcondition
  is {name FVM.DivPost.total}`DivPost.total` ({name}`FVM.terminates_iff_wp_total`). This one needs
  primitives that never diverge, under which the big step is the machine's run;
- at every oracle, it is the absence of divergence, silent or with events, and of a halt with a bad
  outcome ({name}`FVM.terminates_iff_not_diverges`);
- it makes the run safe when the safety claim's bad outcomes and its ends that leave live
  activations are bad for termination too ({name}`FVM.SafeRun.of_terminates`). A language whose
  exit ends a run well but leaves live activations behind proves the two claims apart. The converse
  fails, as the server shows.

```lean
example (hF : F.PrimsNoDivAll) {bad : ε → Prop} {c : C} {s₀ : σ} :
    Terminates F bad (.call c [], s₀) ↔
      ∀ o, wp (callBig F c) (fun _ _ _ _ => True) ((fun e _ _ => ¬ bad e), DivPost.total)
        o s₀ [] :=
  terminates_iff_wp_total hF
```

*Proving it.* A proof is a total-correctness triple of the call whose outcome postcondition excludes
the bad outcomes and whose precondition holds at the start state at every oracle; with primitives
that never diverge, {name}`FVM.Terminates.of_triple` takes it to the judgement. The total rules of
the program-logic and machine layers prove the triple, with a measure on loop states, jumps or calls
that decreases on every round ({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`];
{ref "machine-layer-contracts-on-the-big-step"}[Contracts on the big step]). The memory layer's
local triples, its triples about the owned memory ({ref "memory-layer-the-local-triple"}[The local
triple]), read as plain triples, so a total local triple of a call proves its termination on the
same terms: its precondition holds of the start state, and its error assertion of no bad outcome
({ref "memory-layer-total-rules"}[Total rules]). The memory layer's error assertion by error kind
lets a run end with an exhausted resource, so a proof of termination through a local triple takes
the layer's error assertion for termination, which excludes that end too
({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]).

```lean
example (hF : F.PrimsNoDivAll) {bad : ε → Prop} {c : C} {s₀ : σ} {P : SemM.Assn σ E}
    {Q : R → SemM.Assn σ E} {EU : ε → σ → List E → Prop}
    (ht : ⦃ P ⦄ callBig F c ⦃ Q; (EU, DivPost.total) ⦄) (hP : ∀ o, P o s₀ [])
    (hEU : ∀ e s t, EU e s t → ¬ bad e) :
    Terminates F bad (.call c [], s₀) :=
  Terminates.of_triple hF ht hP hEU
```

Choices shape the measure. A loop that starts from a chosen number has a measure that starts
there, and needs no bound on the oracle's answers. A choice inside the loop may raise a measure by
any amount, as when a two-phase loop over `(x, y)` lowers `x` and resets `y` to a chosen number. No
natural number of `(x, y)` then decreases on every round, but the pair does, in the lexicographic
order ({ref "logic-layer-well-founded-measures"}[Well-founded measures], which also says why
counting the rounds left at each oracle does not avoid that order).

Where the decreasing quantity lives shapes the rule. A counter kept in the state rather than passed
along takes a ghost measure, an index of the invariant
({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]) or of the cut map
({ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]); a recursion whose measure reads the
caller's state takes the total rule with a ghost
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]).

*Refuting it.* One oracle suffices: a run at one oracle that halts with a bad outcome, or that
diverges, refutes the claim ({name}`FVM.not_terminates_of_halts`,
{name}`FVM.not_terminates_of_diverges`). The trace layer's check looks for both at a given oracle: a
halt within its fuel, and a lasso, a return of the run to a configuration and state it went through
({name}`FVM.not_terminates_of_check_bad`, {name}`FVM.not_terminates_of_check_lasso`). A check
whose run halts with an end that is not bad proves termination at its oracle only. A program that
reads no oracle takes the same steps at every one, so its check can be evaluated with the oracle
left as a variable, by `rfl`, and then proves the claim.

*A setup before the call.* Many programs run an initialisation before their first call: they set
their globals, run constructors or a module's start function, and build the first call's
arguments. An initialisation may make choices, allocate and call the program's own functions, and
may end with an outcome or never end. Its choices make the call it returns and the state it reaches
change with the oracle, whereas {name}`FVM.Terminates` starts from one configuration and state, the
same at every oracle. `TerminatesAfter F bad setup s₀` ({name}`FVM.TerminatesAfter`) takes the
initialisation as a _setup_: a computation of the semantic monad that runs from the start state
`s₀` and returns the first call, as in {ref "effects-layer-the-executable-run"}[The executable
run]. It asks, at every oracle `o`, that the setup's run end, either with an outcome that `bad`
does not pick, or with a call `c` in a state `s` such that the step sequence of
`SemM.machineStep F o` from `(.call c [], s)` terminates. For example, a setup may read a number
`n` from the oracle and return the call of a loop that counts down from `n`; the loop's start then
differs from one oracle to the next.

The setup and the machine run at the same oracle, one after the other, as in the executable run: the
machine starts from the state the setup reached, so its choices, which read the oracle at the
counters kept in the state ({name}`FVM.choose`), go on from the counters the setup left. At one
oracle the setup's run is one run, so the judgement holds exactly when, at every oracle, the setup's
run ends with no bad outcome and, if it returns a call, the step sequence at that oracle terminates
from the call and state that the setup reaches there ({name}`FVM.terminatesAfter_iff`). This asks
less than `Terminates` from that call and state, which would ask it of the step sequence at every
oracle, also at the oracles where the setup does not reach them. A setup that only returns a call
gives back {name}`FVM.Terminates` from that call.

A proof takes two total-correctness triples, with primitives that never diverge
({name}`FVM.TerminatesAfter.of_triple`). The setup's triple has a precondition that holds at the
start state at every oracle, and an outcome postcondition that excludes the bad outcomes: an outcome
of the setup ends the run, so a setup that ends with a bad outcome is a bad end of the run. The
triple of each call `c` starts from the setup's postcondition at `c`, which sees the state and the
events that the setup left, and its outcome postcondition excludes the bad outcomes too; at one
oracle, total correctness of the call with no bad outcome, from any history, is termination there
({name}`FVM.machineStep_terminates_iff_wp_total`). A setup that calls the program's functions, as
constructors do, proves its triple with the total contracts of those functions. When the
postcondition of the setup's triple gives `Terminates` from each call it returns, that triple alone
proves the judgement, with primitives that may diverge too
({name}`FVM.TerminatesAfter.of_terminates`).

```lean
example (hF : F.PrimsNoDivAll) {bad : ε → Prop} {setup : SemM ε σ E C} {s₀ : σ}
    {P : SemM.Assn σ E} {Q : C → SemM.Assn σ E} {EU₀ : ε → σ → List E → Prop}
    {Q' : R → SemM.Assn σ E} {EU : ε → σ → List E → Prop}
    (hs : ⦃ P ⦄ setup ⦃ Q; (EU₀, DivPost.total) ⦄) (hP : ∀ o, P o s₀ [])
    (hEU₀ : ∀ e s t, EU₀ e s t → ¬ bad e)
    (hc : ∀ c, ⦃ Q c ⦄ callBig F c ⦃ Q'; (EU, DivPost.total) ⦄)
    (hEU : ∀ e s t, EU e s t → ¬ bad e) :
    TerminatesAfter F bad setup s₀ :=
  TerminatesAfter.of_triple hF hs hP hEU₀ hc hEU
```

With such primitives, the judgement is exactly the total-correctness weakest precondition of the
setup followed by the big-step call, at every oracle, whose outcome postcondition is `¬ bad e`
({name}`FVM.terminatesAfter_iff_wp_total`), as `Terminates` from a call is that of the call alone
({name}`FVM.terminates_iff_wp_total`).

As for `Terminates`, one oracle suffices to refute it: there, a setup that diverges or ends with a
bad outcome, or a step sequence after it that halts with a bad outcome or diverges. The check after
a setup, {name}`FVM.checkAfter`, runs the setup at one oracle, then the trace layer's check from
the call it returns; a bad end or a lasso refutes the judgement. Checks that halt with no bad
outcome at every oracle prove it ({name}`FVM.TerminatesAfter.of_check`). A program that reads no
oracle gets them from one check with the oracle left as a variable, by `rfl`, when its setup runs
no loop and no call, which the kernel cannot evaluate
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]).

*From a start stack.* A language whose machine starts above frames of its own states termination
with {name}`FVM.TerminatesAfterFrom`, whose start stack is a parameter, and checks it with
{name}`FVM.checkAfterFrom`. {name}`FVM.TerminatesAfter` and {name}`FVM.checkAfter` are their forms
on the empty stack, by definition, so one family of theorems serves both. The total-correctness
forms are on the empty stack only: they read the machine's run from the call as the big-step call,
which returns to no frame below it.

*Design.* The judgement is stated on the machine, not as a triple, although the two agree from a
call when the primitives never diverge. The machine's form also speaks of a configuration in the
middle of a run, and relates termination to divergence, to safe runs and to the lasso that refutes
it, which the big step cannot show. After a setup, of these relations only the refutations, by a
divergence or by a lasso, carry over (see the limits). The choices are read at every oracle, as in a
triple: the program must end whichever way they go, and a claim that some choices lead to an end is
a different one.

The setup is a computation run at the same oracles as the machine, not a set of start states given
for each oracle. A bad outcome of the setup is then a bad end of the run, and a setup that never
ends is a divergence of it, with no further condition to state. The run has the shape of the
executable run's ({name}`FVM.Exec.runCall`, on the empty stack): the setup at an oracle, then the
machine from the call it returns, at the same oracle. The two are built alike, and no theorem
relates them directly; the link is indirect: a finished executable run is the setup followed by the
machine from the call it returns ({name}`FVM.Exec.runCall_done`), the computation whose steps the
judgement reads. The check after a setup, {name}`FVM.checkAfter`, runs the setup itself. A set of
start states would need a separate claim that the initialisation ends, and ends well, and the check
could not run it.

A language may also write its initialisation as one of the program's functions, which ends by
calling the first function, and claim `Terminates` from its call; the setup serves an initialisation
that the program does not write as one of its functions, such as a loader's work or the constructor
calls that a runtime makes.

*Limits.*
- The fuel of the check after a setup bounds the machine's steps, not the setup's run, which that
  check reads whole. On a setup that diverges its value is
  {name FVM.TStep.Verdict.unknown}`unknown`, but on a loop that never ends compiled code does not
  return, and the kernel evaluates no loop; such a setup is refuted from its run
  ({name}`FVM.not_terminatesAfter_of_setup_div`).
- After a setup, the judgement has its triple rules, its check and its refutations at one oracle,
  but no counterpart of {name}`FVM.terminates_iff_not_diverges` or of
  {name}`FVM.SafeRun.of_terminates`: no theorem reads it as the absence of divergence, or makes the
  run after the setup a safe run ({name}`FVM.SafeRun`).
- Termination after a setup, from a start stack or not, its rules and its checks are
  provisional: young proof tools that a release may still change without an alias
  ({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]).
- A language that makes some infinite loops undefined behaviour, as a forward-progress rule does,
  counts such a loop as bad only if its semantics ends the run there with that outcome; the
  judgement assumes nothing of the kind, so an infinite loop diverges and does not terminate.
- The trace layer's check is incomplete ({ref "trace-layer-terminating-step-sequences"}[Terminating
  step sequences]).
- The judgement is on the machine, so on a program with one thread. A program with threads runs on
  the pool, whose run also depends on the scheduler: the pool library states its termination at
  every pool oracle and under fair schedulers, a deadlock being a halt that the bad ends judge
  ({ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]).

## Safety after a setup
%%%
tag := "effects-layer-safety-after-a-setup"
%%%

A claim that a program never reaches a bad configuration, such as a call that must not happen or a
check that must never fail, reads every finite prefix of every run, whether or not the run ends.
Its run has the shape of termination after a setup
({ref "effects-layer-proving-termination"}[Proving termination]): a setup computation, then the
machine from the call it returns. _Safety after a setup_, {name}`FVM.SafeAfter` `F G setup st₀ s₀`,
holds when, at every oracle `o`, from each call `c` and state `s` that the setup returns there,
every configuration that the machine's step sequence at `o` reaches from `(.call c st₀, s)` meets
`G o`, a property of the configuration and the language's state read together. This is the trace
layer's safety ({ref "trace-layer-safe-step-sequences"}[Safe step sequences]) at each oracle: a
claim about the configurations reached, not a safe run ({ref "effects-layer-safe-runs"}[Safe
runs]), which also asks progress and returns of the activations that owe them.

- The start stack is a parameter. A language whose machine starts above frames of its own, such
  as a root frame that receives the entry's result, names them as `st₀`, as termination after a
  setup does ({ref "effects-layer-proving-termination"}[Proving termination]).
- The setup's own outcomes are not part of it. A setup that ends with an outcome or diverges
  reaches no configuration, so the judgement holds there, whereas a bad outcome or a divergence of
  the setup at one oracle refutes termination after it. A language that also requires the setup to
  end well states a triple of the setup beside it.
- `G` may read the step. `G o x` may say what the step at `o` from `x` does, so the judgement
  also speaks of the ends of the run: a run that stays within a budget, {name}`FVM.SemM.RunWithin`
  ({ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]), is safety for the
  property that a configuration, and the end its step halts with, have a peak within the budget
  ({name}`FVM.SemM.runWithin_iff_always`).

*The invariant rule.* {name}`FVM.SafeAfter.of_inv` takes a property of the configurations at each
oracle that holds at every configuration the setup starts, is kept by every step of the machine
that continues, and implies `G`. A step whose primitive diverges is read by the event step as a
silent step that keeps the configuration ({name}`FVM.SemM.machineStep_inl_iff`), so the rule asks
the invariant of the machine's own steps only. The rule is exact: the configurations reached from
those that the setup starts form such a property ({name}`FVM.safeAfter_iff_inv`). A triple of the
setup whose precondition holds at the start state at every oracle, and whose postcondition gives
safety from each call it returns, in the state it reached, proves the judgement too, with any
outcome and divergence postconditions ({name}`FVM.SafeAfter.of_triple`). A claim with several
parts splits into one judgement per part ({name}`FVM.safeAfter_and`).

```lean
example {G : Orc → MState C Fr R × σ → Prop} {setup : SemM ε σ E C} {st₀ : List Fr} {s₀ : σ}
    (Inv : Orc → MState C Fr R × σ → Prop)
    (h₀ : ∀ o t c s, setup.run o s₀ = .ret t (.ok c, s) → Inv o (.call c st₀, s))
    (hstep : ∀ o x y es, Inv o x → SemM.cstep (mstep F) o x = .ret es (.inl y) → Inv o y)
    (hG : ∀ o x, Inv o x → G o x) : SafeAfter F G setup st₀ s₀ :=
  SafeAfter.of_inv Inv h₀ hstep hG
```

*Refuting it, and the search.* A refutation needs one oracle: a call that the setup returns there
and a configuration reached from it that breaks `G` ({name}`FVM.not_safeAfter_of_star`).
{name}`FVM.findReachAfter` runs the setup at one oracle, then the trace layer's search from the call
it returns, for a configuration that a Boolean test `p` picks. A hit refutes the judgement for every
`G` that the configurations `p` picks break, and searches that are clear at every oracle prove it
for the configurations that `p` does not pick ({name}`FVM.SafeAfter.of_findReachAfter`), as checks
prove termination after a setup. A setup that ends with an outcome gives
{name FVM.TStep.ReachVerdict.clear}`clear` with that end, since no configuration is reached and the
run ends there; a setup that diverges gives {name FVM.TStep.ReachVerdict.unknown}`unknown`, as the
check after a setup does. The search proves safety only of a run that halts within its fuel, which
bounds the machine's steps, not the setup's run: on a setup that never ends, compiled code does not
return. A program that reads no oracle gets the searches at every oracle from one search with the
oracle left as a variable, by `rfl`, when its setup runs no loop and no call, which the kernel
cannot evaluate, as for the check after a setup.

The judgement, its rules and its search are provisional: young proof tools that a release may still
change without an alias ({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with
FVM]).

# Budgets
%%%
tag := "effects-layer-budgets"
%%%

A language with a budget has two frame semantics, one under the budget and one unbounded
({ref "machine-layer-budgets-and-cuts"}[Budgets]). FVM relates them by one theory, on
{name FVM.SemM}`SemM`, where languages are defined. A language proves that the two versions of each
machine step are related, with a lemma at each charge and the rules elsewhere. With primitives
that never diverge, the theorems on whole runs then follow; completeness also asks a bound on the
whole unbounded run. The first section gives the relation, the second what it gives on runs.

## One computation under two budgets
%%%
tag := "effects-layer-one-computation-under-two-budgets"
%%%

Most primitives never look at the budget. A semantics reads its budget only at its charges
({ref "machine-layer-a-budget-as-a-parameter"}[A budget as a parameter]), and does the same thing
under both budgets everywhere else. {name}`FVM.SemM.BudgetRel` relates the two versions of one
computation, `x` under the budget `b` and `x'` unbounded, at every oracle and state, and asks
nothing of the high-water mark `peak` along a run:

- _completeness_: a halted run of `x'` whose high-water mark ends within `b` is a run of `x`, with
  the same events, result and final state;
- _soundness_: a halted run of `x` that does not end in an overflow, an outcome of the class
  `over` ({name}`FVM.SemM.Overflow`), is a run of `x'`.

The relation is proved rule by rule, and the code that never looks at the budget costs no proof: a
computation is related to itself ({name}`FVM.SemM.BudgetRel.refl`), a shared first part followed by
related continuations is related ({name}`FVM.SemM.BudgetRel.bind_same`), and so are maps and
branches. The peak matters only after a charge, where two different first parts are followed by the
rest. The relation knows only that the peak at the end of the run is within the budget, while the
charge's completeness needs the peak just after the charge within it; so the rest must not lower the
peak. Related first parts followed by related continuations are therefore related when the unbounded
continuations never lower the peak ({name}`FVM.SemM.PeakMono`, which {name Pure.pure}`pure`,
`throw`, `emit` and bind keep; {name}`FVM.SemM.BudgetRel.bind`):

```lean
example {β : Type} {peak : σ → Nat} {over : ε → Prop} {b : Nat} {x x' : SemM ε σ E β}
    {f f' : β → SemM ε σ E α} (hx : SemM.BudgetRel peak over b x x')
    (hf : ∀ a, SemM.BudgetRel peak over b (f a) (f' a))
    (hm : ∀ a, SemM.PeakMono peak (f' a)) :
    SemM.BudgetRel peak over b (x >>= f) (x' >>= f') :=
  hx.bind hf hm
```

The structural rules are registered with the walker ({ref "effects-layer-the-closure-kit"}[The
closure kit]). So `semwalk` takes apart two versions that differ only at their charges, down to the
pairs it cannot relate, the charges, which the language's own lemmas close.
{name FVM.SemM.BudgetRel.bind}`bind` is not registered: applied to a bind whose first parts differ
because they hold a charge, it would split the charge from the rest and leave a monotonicity goal,
where the language's lemma about the charge followed by the rest should close the pair whole.

*Design.* The relation is FVM's one budget theory, and a language with a budget uses it. Asking
completeness of each primitive instead would need a proof that every primitive keeps the peak, also
of those that never look at the budget
({ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness]). Here
relating a machine step needs that proof only after a charge. On whole runs, completeness asks a
bound on the whole unbounded run ({name}`FVM.SemM.RunWithin`), or, for the relation itself, that
every unbounded machine step keep the peak.

## Budgets at every oracle
%%%
tag := "effects-layer-budgets-at-every-oracle"
%%%

Let `F` be a frame semantics under a budget and `F'` the unbounded one, both with primitives that
never diverge ({name}`FVM.FrameSem.PrimsNoDivAll`), with the two versions of every machine step
related: `∀ x, BudgetRel peak over b (mstep F x) (mstep F' x)`. The first rule for a frame semantics
({ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics]) makes
the budget a parameter of the frame semantics, not a value of the reader, so each theorem of this
section compares `F` and `F'` at the same oracles. For one machine step, an unbounded step whose end
is within the budget is the bounded step, and a bounded step that does not end the run in an
overflow is the unbounded step ({name}`FVM.SemM.BudgetRel.machineStep_complete`,
{name}`FVM.SemM.BudgetRel.machineStep_sound`).

So the bounded machine's event step agrees with the unbounded one except where it overflows, and
the trace layer's fact on such steps applies
({ref "trace-layer-budgets-on-the-trace-base"}[Budgets on the trace base]). At every oracle and
state, the bounded call is the unbounded call, or it takes the unbounded call's steps, with their
events, to a configuration from which its own next step overflows
({name}`FVM.SemM.BudgetRel.callBig_cases`):

```lean
example {F' : FrameSem (SemM ε σ E) C Fr R} {peak : σ → Nat} {over : ε → Prop} {b : Nat}
    (hF : F.PrimsNoDivAll) (hF' : F'.PrimsNoDivAll)
    (hrel : ∀ x, SemM.BudgetRel peak over b (mstep F x) (mstep F' x)) (o : Orc) (c : C) (s : σ) :
    (callBig F c).run o s = (callBig F' c).run o s ∨
      ∃ l x l' e s', (SemM.machineStep F' o).Star (.call c [], s) l x ∧
        SemM.machineStep F o x = (l', .inr (.error e, s')) ∧ over e ∧
        (callBig F c).run o s = .ret (l ++ l') (.error e, s') ∧
        (callBig F' c).run o s = T.prepend l ((SemM.machineStep F' o).run x) :=
  SemM.BudgetRel.callBig_cases hF hF' hrel o c s
```

Soundness and divergence follow: a bounded call that does not end in an overflow is the unbounded
call, and one that diverges diverges unbounded with the same stream
({name}`FVM.SemM.BudgetRel.callBig_sound`, {name}`FVM.SemM.BudgetRel.callBig_div`).

Contracts carry over by the same cases, with no bound on the run. A triple of the unbounded call
holds of the bounded call once its outcome postcondition also accepts an overflow
({name}`FVM.SemM.BudgetRel.callBig_triple_of_unbounded`). So a language proves a call correct once,
with no budget, and the proof serves under the budget:

```lean
example {F' : FrameSem (SemM ε σ E) C Fr R} {peak : σ → Nat} {over : ε → Prop} {b : Nat}
    (hF : F.PrimsNoDivAll) (hF' : F'.PrimsNoDivAll)
    (hrel : ∀ x, SemM.BudgetRel peak over b (mstep F x) (mstep F' x)) {c : C}
    {P : SemM.Assn σ E} {Q : R → SemM.Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (h : Triple (callBig F' c) P Q (EU, D)) :
    Triple (callBig F c) P Q (fun e s hist => over e ∨ EU e s hist, D) :=
  SemM.BudgetRel.callBig_triple_of_unbounded hF hF' hrel h
```

Conversely, a triple of the bounded call whose outcome postcondition excludes every overflow holds
of the unbounded call ({name}`FVM.SemM.BudgetRel.callBig_triple_of_bounded`). Both keep the
divergence postcondition, since a bounded call diverges only as the unbounded call does.

Completeness needs more than the end of the run. An unbounded run that ends within the budget may
have gone beyond it in between, where the bounded machine stops. {name}`FVM.SemM.RunWithin` asks
the bound of every configuration that the unbounded run reaches and of every end; an invariant of
the run that bounds the peak gives it ({name}`FVM.SemM.RunWithin.of_inv`). Under it, the
two machines agree on the configurations that run reaches
({name}`FVM.SemM.BudgetRel.agreeOn_of_within`), so its step sequences are the bounded machine's,
and the two calls are equal, whether they halt or not ({name}`FVM.SemM.BudgetRel.callBig_complete`).
When every unbounded machine step keeps the peak, the end bounds the whole run, and the two calls
are themselves related as two versions of one computation ({name}`FVM.SemM.BudgetRel.callBig_rel`).

*Limits.*
- The events that the step that overflows emitted are not compared with the unbounded run's: the
  relation of the two machine steps says nothing of a step that overflows. The events before it
  are a prefix of the unbounded run's.
- Completeness asks the bound of the whole run, or machine steps that keep the peak; the end of the
  run alone does not suffice.

# Environment frames
%%%
tag := "effects-layer-environment-frames"
%%%

A program may call code that the semantics does not define, such as an external function or a call
to the host. The call still acts on the run: the callee may change memory, return, let an
exception out, end the program, call back into the program, or never return. The effects layer
gives such a call as one more frame of the language, an _environment frame_, whose steps read
environment answers ({ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices
and environment answers]). A triple holds for every environment answer, so it then holds whatever
the callee does among what the program allows it.

## Environment actions
%%%
tag := "effects-layer-environment-actions"
%%%

Each step of an environment frame does the environment's effect on memory, then one _environment
action_ ({name}`FVM.EnvAct`), decoded from one environment answer `k` as the action of rank `k % 6`
in this list:

- {name FVM.EnvAct.ret}`ret`: return a value to the caller;
- {name FVM.EnvAct.unwind}`unwind`: let an exception out of the call;
- {name FVM.EnvAct.exit}`exit`: end the program with a status, after the language's _exit
  processing_, such as running the handlers registered for the end of the program;
- {name FVM.EnvAct.abort}`abort`: end the program abnormally;
- {name FVM.EnvAct.spin}`spin`: step again; spinning forever is divergence;
- {name FVM.EnvAct.callback}`callback`: call a function of the program, the frame suspended until
  that call returns.

A seventh value, {name FVM.EnvAct.none}`none`, comes only from the fallback that the next paragraph
defines, and ends the step with an outcome that the language gives.

A language removes actions by what the callee's declaration guarantees: a function declared never
to return allows no {name FVM.EnvAct.ret}`ret`, for instance. Those guarantees give the allowed set
of actions, in the sense of the choice layer's decoders
({ref "choice-layer-decoded-choices"}[Decoded choices]), and the language names a _fallback_, the
action taken for an answer whose action is not allowed. The decoder {name}`FVM.EnvAct.decode` maps
an answer to its action when it is allowed, and to the fallback otherwise; a fallback of
{name FVM.EnvAct.none}`none` takes no action, and the language says what follows. The decoder is
onto the allowed set ({name}`FVM.EnvAct.decode_onto`): every allowed action other than
{name FVM.EnvAct.none}`none` is taken under some answer, so no allowed behaviour of the callee is
lost, as with a complete decoder of the choice layer
({ref "choice-layer-soundness-and-completeness-of-a-decoder"}[Soundness and completeness of a
decoder]). For a call that may only return or let an exception out, with
{name FVM.EnvAct.ret}`ret` as the fallback, the answers 0 to 5 decode to:

```lean
example : (List.range 6).map (EnvAct.decode (fun a => a == .ret || a == .unwind) .ret) =
    [.ret, .unwind, .ret, .ret, .ret, .ret] := rfl
```

Notice that the answers 2 to 5, whose actions the call does not allow, decode to the fallback.

*Design.* One answer decides the action, whatever the allowed set: the allowed set changes only what
the answer decodes to. So two programs that differ only in the guarantees of a declaration read the
environment oracle at the same indices, and their environment answers stay aligned, as a
refinement between them needs ({ref "choice-layer-two-oracles-in-a-refinement"}[Two oracles in a
refinement]).

## The environment model
%%%
tag := "effects-layer-the-environment-model"
%%%

A language gives its environment frames as hooks, the fields of an _environment model_
({name}`FVM.EnvModel`), among them the memory effect, the allowed actions and the fallback, the
_boundary checks_ (the language's checks of the arguments at the frame's first step), the _callback
targets_ (the functions the environment may call back), how answers become a returned value or the
call of a callback, what a callback's result does to the environment, and exit processing
({ref "effects-layer-fvmeffectsenvframe"}[the reference lists the hooks]). FVM builds the frame's
two primitives from them, the step {name}`FVM.EnvModel.step` and the resume, which the language's
{name FVM.FrameSem.fstep}`fstep` and {name FVM.FrameSem.resume}`resume` call on an environment
frame.

The step runs the boundary checks on the frame's first step, the memory effect and the callback
targets, then reads one environment answer and does the action it decodes to
({name}`FVM.EnvModel.step_eq`). A callback reads a second answer that picks one of the targets;
there is one when the model's fallback is allowed and the model allows no callback without a target
(the reference gives both conditions). An exit reads a status answer. The resume gives a callback's
result to the environment, which then acts again, or goes on with exit processing.

The memory effect may be absent, when the state does not give the environment the whole memory.
Every step then raises the model's outcome for an unsupported step, rather than guess what the
environment could do to a memory it cannot see. The boundary checks still run first, on the
frame's first step ({name}`FVM.EnvModel.step_unsupported`): a check that fails ends the step with
the language's outcome, which an unsupported outcome raised before the checks would hide.

*Design.* The step is FVM's and the hooks are the language's, so every language reads the
environment the same way: one answer decides the action, read after the memory effect, and the
decoder's theorems carry over to every model, under their hypotheses.

*Limits.* What the environment does to memory, what an exception or an exit action does, and what
follows {name FVM.EnvAct.none}`none` are the language's hooks: the effects layer fixes only the
protocol.

# The closure kit
%%%
tag := "effects-layer-the-closure-kit"
%%%

A language proves some properties of every one of its definitions: that its primitives never diverge
({ref "effects-layer-primitives-that-never-diverge-at-every-oracle"}[Primitives that never diverge
at every oracle]), that each reads its oracles at its counters
({ref "effects-layer-reading-the-oracles-only-at-the-counters"}[Reading the oracles only at the
counters]), that each is relocatable ({ref "choice-layer-the-side-condition-on-the-source"}[The side
condition on the source]), that none raises an outcome of a given kind, or what each leaves of the
state. Each such property holds of {name Pure.pure}`pure` and passes through bind (state by state,
for the reading at the counters), so its proof follows the code of the definition, one rule per
construct, down to the definitions it uses. The _closure kit_ gives these properties their rules,
and the _walker_ `semwalk` applies them, so that the proof of a definition is to unfold it and walk
its body.

## Closed properties
%%%
tag := "effects-layer-closed-properties"
%%%

A property `Φ` of computations of every result type is _closed_ ({name}`FVM.SemM.Closed`) when it
holds of {name Pure.pure}`pure` and passes through bind. The other structural rules follow from
these two: maps, the loops over a list or an array, {name}`List.mapM` and {name}`List.foldlM`. So a
closed property needs its two laws and one rule per command (reading and writing the state, a
choice, an event, a throw and a handler), some with a side condition: a property that no run ends
in an outcome of a given kind accepts `throw e` only when `e` is not of that kind, and counts
only the handler's own outcomes at a handler.

The kit's properties are closed, or, for the reading at the counters, closed in their form from
every state: no divergence at given oracles ({name}`FVM.SemM.NoDiv`), no outcome of a kind, the
reading at the counters, relocation (running the same from another internal counter, under an
internal oracle shifted to match), and what a computation keeps of the state
({ref "effects-layer-fvmeffectswalk"}[the reference says where each property's rules are
registered]).

The last is `Fixes f x` ({name}`FVM.Fixes`): every run of `x` that ends, with a value or an
outcome, ends in a state on which the function `f` of the state takes the value it took at the
start, whatever the oracles. A caller's facts that depend on the state only through `f` then
survive the call ({ref "effects-layer-keeping-part-of-the-state"}[Keeping part of the state]).

Two combinators of closed properties are closed: the product `Both Φ Ψ` ({name}`FVM.SemM.Both`), so
that one walk proves two properties, and the guard `Guard C Φ` ({name}`FVM.SemM.Guard`), the
property under a hypothesis `C`. So the body of a definition is taken apart once for all the
components. The relation of a computation under two budgets is not a property of one computation,
but its structural rules are registered too
({ref "effects-layer-one-computation-under-two-budgets"}[One computation under two budgets]).

## Walking a definition
%%%
tag := "effects-layer-walking-a-definition"
%%%

The walker applies rules backwards. On a goal `Φ x`, a property of the code `x`, a rule for bind
turns `Φ (x >>= f)` into `Φ x` and `Φ (f a)` for every `a`, and so on through maps, the loops over
lists and arrays, `if` and `match` (by `split`), down to _leaves_: a command whose rule has no
premise, a hypothesis, or a definition whose lemma is registered. Rules and leaves are lemmas
registered with the attribute `@[semwalk]`. A language proves its definitions in order, each by one
walk, and registers each lemma, so that the walks of the definitions that use it end there.

Here two definitions whose state is a number are proved never to diverge
({name FVM.SemM.NoDiv}`SemM.NoDiv`, at the oracles `o`). The first lemma is registered, and the walk
of the second ends at it at both calls, then splits the branch, whose two sides are leaves:

```lean
def incr : SemM Bool Nat Unit Nat := do
  let n ← get
  set (n + 1)
  pure n

@[semwalk] theorem noDiv_incr (o : Orc) : SemM.NoDiv incr o := by
  unfold incr; semwalk

def incrTwice : SemM Bool Nat Unit Nat := do
  let a ← incr
  let b ← incr
  if a < b then pure (a + b) else throw false

example (o : Orc) : SemM.NoDiv incrTwice o := by
  unfold incrTwice; semwalk
```

A side goal that no rule matches, such as the fact that the outcome of a
{name MonadExcept.throw}`throw` is not of a kind that the property excludes, goes to a
_discharger_, the tactic given as `semwalk (disch := tac)`. Here a loop adds to the first component
of the state, and the walk proves that it keeps the second; at each {name}`modify`, the rule of
{name FVM.Fixes}`Fixes` leaves the side goal that the update keeps the second component, which
`rfl` closes:

```lean
def addAll (l : List Nat) : SemM Bool (Nat × Nat) Unit Unit := do
  for n in l do
    modify fun s => (s.1 + n, s.2)

example (l : List Nat) : Fixes Prod.snd (addAll l) := by
  unfold addAll; semwalk (disch := rfl)
```

A goal that the walk cannot take apart is left open, for the proof that follows.

The walker finds its rules in one registry, by the property and the definition in the goal, the
most specific first ({ref "effects-layer-the-registry"}[The registry]). Registration reads only a
lemma's statement, never its proof, so the proofs of a language's definitions elaborate in
parallel. A variant of the walker, `semwalk_idx`, also computes a value from the code, such as a
bound on the number of events a run emits ({ref "effects-layer-a-computed-index"}[A computed
index]).

## Keeping part of the state
%%%
tag := "effects-layer-keeping-part-of-the-state"
%%%

A caller's facts about the state survive a call when the callee leaves the parts they mention as it
found them: `Fixes f x` ({name}`FVM.Fixes`, {ref "effects-layer-closed-properties"}[Closed
properties]). The property is closed ({name}`FVM.Fixes.closed`). It holds of a `modify g` when `g`
keeps `f`, a side goal that `rfl` closes when `g` sets other fields
({ref "effects-layer-walking-a-definition"}[Walking a definition] shows one), and of a choice when
bumping its counter does not change `f`.

A computation that keeps `f` keeps every function of `f` ({name}`FVM.Fixes.comp`). A computation
that reads the state with {name MonadState.get}`get` and later writes a state built from it keeps
`f` from a start on which `f` is known: `FixesFrom f v x` ({name}`FVM.FixesFrom`) says that every
run from a state on which `f` is `v` ends in one on which `f` is `v`, and lets a
{name MonadState.get}`get` name the state it read ({name}`FVM.FixesFrom.get_bind`).

## Keeping an invariant
%%%
tag := "effects-layer-keeping-an-invariant"
%%%

A proof of safety often needs a fact about the state at every configuration that a run of the
machine reaches, such as "the first counter is at most the second", that no part of the state
carries alone: a step may change both counters and keep the fact. `SemM.Preserves P x`
({name}`FVM.SemM.Preserves`) says that every run of `x` from a state that satisfies `P` ends, with
a value or an outcome, in a state that satisfies `P`, at every oracle; a run that diverges ends in
no state. The property is closed ({name}`FVM.SemM.Preserves.closed`). It holds of a
{name MonadState.get}`get` that names the state it read ({name}`FVM.SemM.Preserves.get_bind`), of
a {name MonadStateOf.set}`set` of a state that satisfies `P`, and of a {name}`modify` that keeps
`P`. `FixesFrom f v` is, by definition, the invariant `f s = v` ({name}`FVM.FixesFrom.preserves`),
and a computation that keeps `f` keeps every property of `f` ({name}`FVM.SemM.Preserves.of_fixes`).

The invariant is proved of the three primitives of a frame semantics, and the machine layer does
the rest. A machine step maps the run of one primitive to the next configuration, or ends at once
with {name Pure.pure}`pure`, so a property of computations that `<$>` and
{name Pure.pure}`pure` keep holds of every machine step once it holds of
{name FVM.FrameSem.init}`init`, {name FVM.FrameSem.fstep}`fstep` and
{name FVM.FrameSem.resume}`resume` ({name}`FVM.mstep_of`), whatever the shapes of the frames. An
invariant that the primitives keep is kept by every machine step
({name}`FVM.SemM.Preserves.mstep`), and so by each step of the machine's event step: one that
continues, the silent step that reads a diverging primitive included
({name}`FVM.SemM.Preserves.machineStep`), and one that ends
({name}`FVM.SemM.Preserves.machineStep_end`). Every configuration that a run reaches from one that
satisfies the invariant satisfies it ({name}`FVM.SemM.Preserves.star`), and so does the state where
the run halts, with a result or an outcome ({name}`FVM.SemM.Preserves.halts`).

The declarations of this section and {name}`FVM.mstep_of` are provisional: young proof tools that a
release may still change without an alias
({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]).

# How the parts fit
%%%
tag := "effects-layer-how-the-parts-fit"
%%%

Five laws tie the layer's parts together:

:::table +header
*
  * law
  * name
  * what it connects
*
  * a run at the oracles `o` is the run of the trace layer's monad at `o`
  * {name}`FVM.SemM.run_eq_semB`
  * {name FVM.SemM}`SemM` and the theorems of the machine and trace layers
    ({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads])
*
  * a triple holds exactly when its precondition implies the weakest precondition at every oracle
  * {name}`FVM.SemM.triple_iff`
  * a proof and every resolution of the choices and every environment answer
*
  * the triple of a program's erasure over the log base is its triple over
    {name FVM.SemM}`SemM` whose divergence postcondition ignores the trace
  * {name}`FVM.SemM.triple_erase_iff`
  * the log base and {name FVM.SemM}`SemM`
*
  * `choose k` reads `o.get k (tick s k)` and bumps that counter
  * {name}`FVM.choose_run`
  * the oracles and the counters in the state; reading at the counters, and replay
*
  * a property that holds of {name Pure.pure}`pure` and passes through bind passes through maps
    and loops
  * {name}`FVM.SemM.Closed.map` and the lemmas beside it
  * a definition and the walk of its body: no divergence for adequacy, relocation for refinement
:::

```lean -show
end EffectsLayer
```

# Reference
%%%
tag := "effects-layer-reference"
%%%

Modules `FVM.Core.Effects.*`, gathered by `FVM.Core.Effects`, one section each. Every section lists
its main declarations, then shows the docstrings of the most important ones.

The theorems of the lower layers are, for the most part, not stated again on {name FVM.SemM}`SemM`:
they hold at every oracle through the bridges of `FVM.Core.Effects.Monad` and
`FVM.Core.Effects.Adequacy` ({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]).
The name of a {name FVM.SemM}`SemM` form that is stated is that of the lower theorem with the prefix
`T.`, `SemT.` or `SemB.` replaced by `SemM.`: the trace layer's {name}`FVM.SemT.stuck_spec` becomes
{name}`FVM.SemM.stuck_spec`. Two kinds of names are exceptions:

- the assumption on the primitives, {name}`FVM.FrameSem.PrimsNoDivAll`, and its lemmas, which stay
  in the namespace `FrameSem` so that dot notation finds them on a frame semantics `F`
  (`F.PrimsNoDivAll`, as the trace layer's `F.PrimsNoDiv`);
- the bridges to fixed oracles, which have no lower form, such as {name}`FVM.SemM.machineStep_at`
  and {name}`FVM.SemM.cstep_mstep_at`.

## `FVM.Core.Effects.Oracle`
%%%
tag := "effects-layer-fvmeffectsoracle"
%%%

The oracles, the counters, and the command that reads an oracle
({ref "effects-layer-choices"}[Choices]).

- {name}`FVM.Oracle`, {name}`FVM.ChoiceKind`, and {name}`FVM.Orc` with {name}`FVM.Orc.get` and
  {name}`FVM.Orc.zero`.
- {name}`FVM.Ticks`, with {name}`FVM.Ticks.get`, {name}`FVM.Ticks.bump`,
  {name}`FVM.Ticks.get_bump` and {name}`FVM.Ticks.bump_comm`.
- {name}`FVM.HasTicks` and its three laws; {name}`FVM.HasTicks.tick`, {name}`FVM.HasTicks.bump`,
  {name}`FVM.HasTicks.ticks_bump`, {name}`FVM.HasTicks.tick_bump_self`,
  {name}`FVM.HasTicks.tick_bump_of_ne`, {name}`FVM.HasTicks.tick_bump_int_env`,
  {name}`FVM.HasTicks.tick_bump_env_int` and {name}`FVM.HasTicks.bump_comm`; the instance
  {name}`FVM.instHasTicksTicks`, by which {name FVM.Ticks}`Ticks` is the smallest state with
  counters.
- {name}`FVM.choose`, {name}`FVM.chooseInt`, {name}`FVM.chooseEnv`, {name}`FVM.choose_run` and
  {name}`FVM.choose_spec`.
- Oracles from lists, and replay: {name}`FVM.Orc.ofList`, with {name}`FVM.Orc.ofList_int` and
  {name}`FVM.Orc.ofList_env`, answers from two lists, and zero past their ends; empty lists answer
  as {name}`FVM.Orc.zero` ({name}`FVM.Orc.ofList_nil`); and a choice at `ofList` oracles reads its
  list at its counter ({name}`FVM.chooseInt_ofList`, {name}`FVM.chooseEnv_ofList`).
  In compiled code, {name}`FVM.Orc.ofList_eq_ofListArray` (`@[csimp]`) puts
  {name}`FVM.Orc.ofListArray`, which reads the lists through arrays, in the place of
  {name FVM.Orc.ofList}`Orc.ofList`.
  {name}`FVM.Orc.record` keeps an oracle's answers at the indices less than given counters, and
  {name}`FVM.Orc.replay` answers them back, and zero from the counters on, agreeing with the oracle
  at those indices ({name}`FVM.Orc.replay_get_lt`). That is what a proof that a run repeats at the
  replay of the answers it read needs ({ref "effects-layer-replaying-a-run"}[Replaying a run]); the
  library `Concurrency.Pool` proves it for its runs ({ref "pool-layer-replaying-a-run"}[Replaying a
  run]).
- Choices in order: {name}`FVM.Ticks.get_bump_self`, {name}`FVM.Ticks.bumps` and
  {name}`FVM.Ticks.bumps_get`, the counters after a sequence of choices; {name}`FVM.Orc.reads`, the
  answers of a sequence of choices, with {name}`FVM.Orc.reads_eq`, {name}`FVM.Orc.reads_replicate`,
  {name}`FVM.Orc.reads_ofList_int` and {name}`FVM.Orc.reads_ofList_env`; oracles that agree where a
  sequence reads give it the same answers ({name}`FVM.Orc.reads_congr`), so the replay up to its end
  counters gives it the answers it read ({name}`FVM.Orc.reads_replay`).

Tests: `FVM.Tests.Core.Effects.Oracle` checks, by running and by `vcgen`, that each kind of choice
reads its own oracle and advances only its own counter, on a state with a field besides its
counters, and that an internal choice and an environment answer give the same run in either order.
It also reads oracles from lists, one entry per choice of their kind, runs a program again at the
replay of the answers it read, and reads a sequence of choices' answers back from the replay. In
compiled code, a definition that calls {name FVM.Orc.ofList}`Orc.ofList` calls
{name FVM.Orc.ofListArray}`Orc.ofListArray` (checked on the compiler's output), and 100000
answers read from a list of that length come back at once, where reading the list would walk about
5·10⁹ entries.

{docstring FVM.Oracle}

{docstring FVM.ChoiceKind}

{docstring FVM.Orc}

{docstring FVM.Ticks}

{docstring FVM.HasTicks}

{docstring FVM.HasTicks.bump}

{docstring FVM.choose}

{docstring FVM.choose_spec}

{docstring FVM.Orc.ofList}

{docstring FVM.Orc.ofListArray}

{docstring FVM.Orc.ofList_eq_ofListArray}

{docstring FVM.Orc.replay}

{docstring FVM.Orc.replay_get_lt}

{docstring FVM.Orc.reads_replay}

## `FVM.Core.Effects.Monad`
%%%
tag := "effects-layer-fvmeffectsmonad"
%%%

The semantic monad, its run and its weakest precondition
({ref "effects-layer-the-semantic-monad"}[The semantic monad]).

- {name}`FVM.SemM`, {name}`FVM.SemM.Assn`, {name}`FVM.SemM.EPost`.
- The run: {name}`FVM.SemM.run`, {name}`FVM.SemM.ext`, {name}`FVM.SemM.run_eq_semB`,
  {name}`FVM.SemM.run_pure`, {name}`FVM.SemM.run_bind`, {name}`FVM.SemM.run_throw`.
- Weakest preconditions: {name}`FVM.SemM.wp_eq_run`, {name}`FVM.SemM.wp_eq`,
  {name}`FVM.SemM.triple_iff`, {name}`FVM.SemM.wp_mono_at`.
- {name}`FVM.SemM.emit`, with {name}`FVM.SemM.run_emit` and {name}`FVM.SemM.emit_spec`.
- Admissibility: {name}`FVM.SemM.adm_run`, {name}`FVM.SemM.adm_wp`,
  {name}`FVM.SemM.adm_wp_partial`, {name}`FVM.SemM.adm_triple`,
  {name}`FVM.SemM.adm_triple_partial`, {name}`FVM.SemM.adm_triple_always`; the bottom, which
  meets no total weakest precondition, so total correctness is not admissible: {name}`FVM.SemM.bot`,
  {name}`FVM.SemM.bot_eq`, {name}`FVM.SemM.not_wp_bot_total`.
- An event predicate on every event of every run: {name}`FVM.SemM.safePost`,
  {name}`FVM.SemM.safeEPost`, {name}`FVM.SemM.wp_safe_iff`, {name}`FVM.SemM.adm_triple_safe`.
- Properties closed under the monad's structure ({ref "effects-layer-closed-properties"}[Closed
  properties]): {name}`FVM.SemM.Closed`, and its rules {name}`FVM.SemM.Closed.map`,
  {name}`FVM.SemM.Closed.discard`, {name}`FVM.SemM.Closed.mapM`, {name}`FVM.SemM.Closed.forIn`,
  {name}`FVM.SemM.Closed.forIn_array`, {name}`FVM.SemM.Closed.foldlM`.

Tests: `FVM.Tests.Core.Effects.Monad` runs recursive definitions that emit, read an oracle, throw
and catch; proves a block by `vcgen` and a loop by fixpoint induction; proves an event predicate on
every event of a run that never ends; and checks that the outcome postcondition sees the events
emitted before the outcome. `FVM.Tests.Core.Effects.Generic` applies the theorems of the iteration,
logic and machine layers on {name FVM.SemM}`SemM`.

{docstring FVM.SemM}

{docstring FVM.SemM.run_eq_semB}

{docstring FVM.SemM.wp_eq}

{docstring FVM.SemM.triple_iff}

{docstring FVM.SemM.emit_spec}

{docstring FVM.SemM.adm_triple}

{docstring FVM.SemM.wp_safe_iff}

{docstring FVM.SemM.Closed}

## `FVM.Core.Effects.Erase`
%%%
tag := "effects-layer-fvmeffectserase"
%%%

The semantic monad over the log base, and the erasure to it, of a program and of a frame semantics
with its machine and its big step
({ref "effects-layer-the-semantic-monad-over-the-log-base"}[The semantic monad over the log base]).

- {name}`FVM.LogM`, {name}`FVM.LogM.emit`; {name}`FVM.SemM.erase`, {name}`FVM.SemM.erase_apply`,
  {name}`FVM.SemM.erase_iterMorph`.
- The erasure of each command: {name}`FVM.SemM.erase_pure`, {name}`FVM.SemM.erase_bind`,
  {name}`FVM.SemM.erase_map`, {name}`FVM.SemM.erase_seqRight`, {name}`FVM.SemM.erase_ite`,
  {name}`FVM.SemM.erase_throw`, {name}`FVM.SemM.erase_read`, {name}`FVM.SemM.erase_get`,
  {name}`FVM.SemM.erase_set`, {name}`FVM.SemM.erase_modify`, {name}`FVM.SemM.erase_choose`,
  {name}`FVM.SemM.erase_emit`, {name}`FVM.SemM.erase_tryCatch`; {name}`FVM.SemM.erase_of_run_pure`.
- {name}`FVM.SemM.erase_iter` and {name}`FVM.SemM.erase_eq_none_iff`; triples:
  {name}`FVM.SemM.wp_erase`, {name}`FVM.SemM.triple_erase_iff`, {name}`FVM.SemM.triple_of_erase`.
- A frame semantics: {name}`FVM.FrameSem.erase`, {name}`FVM.SemM.runM_erase`,
  {name}`FVM.SemM.callBig_erase`.

Tests: `FVM.Tests.Core.Effects.Erase` erases runs, applies the commutation with loops, and carries a
triple proved over {name FVM.LogM}`LogM` to {name FVM.SemM}`SemM`. It also erases the machine and
the big step of a frame semantics whose primitives emit events and throw, and of one that reads the
internal oracle at each call but the last: the erased runs give the same events and the same result
or outcome, and a call that never ends erases to {name Option.none}`none`.

{docstring FVM.LogM}

{docstring FVM.SemM.erase}

{docstring FVM.SemM.erase_iterMorph}

{docstring FVM.SemM.erase_iter}

{docstring FVM.SemM.wp_erase}

{docstring FVM.SemM.triple_erase_iff}

{docstring FVM.FrameSem.erase}

{docstring FVM.SemM.runM_erase}

{docstring FVM.SemM.callBig_erase}

## `FVM.Core.Effects.Adequacy`
%%%
tag := "effects-layer-fvmeffectsadequacy"
%%%

The bridges to fixed oracles for loops and the machine, and primitives that never diverge at every
oracle ({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads];
{ref "effects-layer-primitives-that-never-diverge-at-every-oracle"}[Primitives that never diverge
at every oracle]).

- At fixed oracles: {name}`FVM.SemM.cstep`, {name}`FVM.SemM.run_iter`.
- Runs that never diverge: {name}`FVM.SemM.NoDiv`, {name}`FVM.SemM.noDiv_iff`,
  {name}`FVM.SemM.noDiv_pure`, {name}`FVM.SemM.noDiv_throw`, {name}`FVM.SemM.noDiv_emit`,
  {name}`FVM.SemM.noDiv_bind`, {name}`FVM.SemM.noDiv_map`.
- {name}`FVM.FrameSem.PrimsNoDivAll`, {name}`FVM.FrameSem.PrimsNoDivAll.at`,
  {name}`FVM.FrameSem.primsNoDivAll_iff`.
- The bridges to fixed oracles, through the machine layer's {name}`FVM.mstep_run_reader`:
  {name}`FVM.SemM.mstep_at`, {name}`FVM.SemM.cstep_mstep_at`, {name}`FVM.SemM.machineStep`,
  {name}`FVM.SemM.machineStep_at`.
- A machine step from its primitive's run: {name}`FVM.SemM.mstep_noDiv`, {name}`FVM.SemM.run_map`,
  {name}`FVM.SemM.machineStep_eq_of_run`.

Tests: `FVM.Tests.Core.Effects.Adequacy` proves that the primitives of a frame semantics over
{name FVM.SemM}`SemM` never diverge, lifts the trace layer's adequacy to every oracle, computes
machine steps at fixed oracles, and checks the bridges. `FVM.Tests.Core.Effects.Toy` instantiates
the machine tests' toy language at {name FVM.SemM}`SemM`. Its frame semantics serves this module,
`FVM.Tests.Core.Effects.Erase` and `FVM.Tests.Core.Effects.Generic`.

{docstring FVM.FrameSem.PrimsNoDivAll}

{docstring FVM.FrameSem.primsNoDivAll_iff}

{docstring FVM.SemM.machineStep}

{docstring FVM.SemM.machineStep_at}

{docstring FVM.SemM.run_iter}

## `FVM.Core.Effects.Bounded`
%%%
tag := "effects-layer-fvmeffectsbounded"
%%%

The rules on {name FVM.Stuck.stuck}`stuck` that `simp` and `vcgen` use on an unrolling over
{name FVM.SemM}`SemM`; the bounded checks themselves hold at every oracle through the bridges
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]).

- {name}`FVM.SemM.run_stuck` and {name}`FVM.SemM.stuck_spec`.

Tests: `FVM.Tests.Core.Effects.Bounded` finds an outcome with an unrolling and lifts the machine
layer's theorems to every oracle; it proves the unwinding assertion by `vcgen` on
{name FVM.SemM}`SemM`, and applies the machine layer's forms on the trace base and on the log base.

{docstring FVM.SemM.stuck_spec}


## `FVM.Core.Effects.TimeTravel`
%%%
tag := "effects-layer-fvmeffectstimetravel"
%%%

The any-behaviour reading on {name FVM.SemM}`SemM`, with the environment oracle fixed
({ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every environment oracle]).

- {name}`FVM.SemM.ReachesUB`, with {name}`FVM.SemM.reachesUB_iff`.
- {name}`FVM.SemM.behAny`, with {name}`FVM.SemM.behAny_eq`; {name}`FVM.SemM.behAny_iff_exc`.
- {name}`FVM.SemM.spec`, {name}`FVM.SemM.spec_eq` and {name}`FVM.SemM.behAny_iff_wp`;
  {name}`FVM.SemM.ub_post_true_unsound`.

Tests: `FVM.Tests.Core.Effects.TimeTravel` shows that a program that emits an event and then reaches
the class of outcomes under some oracles fails a non-trivial specification in both readings, that an
outcome outside the class is not read as any behaviour, and that a run that never ends does not
reach the class. It also checks the bridges to the trace layer's monad, and lifts the exception
reading as a `wp` to every oracle.

{docstring FVM.SemM.ReachesUB}

{docstring FVM.SemM.behAny}

{docstring FVM.SemM.behAny_iff_exc}

{docstring FVM.SemM.behAny_iff_wp}

{docstring FVM.SemM.ub_post_true_unsound}

## `FVM.Core.Effects.TickRead`
%%%
tag := "effects-layer-fvmeffectstickread"
%%%

Computations that read their oracles only at their counters
({ref "effects-layer-reading-the-oracles-only-at-the-counters"}[Reading the oracles only at the
counters]).

- {name}`FVM.TickReadAt`, {name}`FVM.TickRead`.
- From a run: {name}`FVM.TickReadAt.of_run`.
- The calculus: {name}`FVM.TickReadAt.choose`; {name}`FVM.TickReadAt.pure`,
  {name}`FVM.TickReadAt.throw`, {name}`FVM.TickReadAt.get`, {name}`FVM.TickReadAt.get_bind`;
  {name}`FVM.TickReadAt.set` and {name}`FVM.TickReadAt.modify`, when no counter moves back;
  {name}`FVM.SemM.emit_tickRead`, {name}`FVM.TickRead.liftExcept`; {name}`FVM.TickReadAt.bind`,
  {name}`FVM.TickReadAt.map`, {name}`FVM.TickReadAt.tryCatch`; {name}`FVM.TickRead.pure`,
  {name}`FVM.TickRead.throw`, {name}`FVM.TickRead.bind`, {name}`FVM.TickRead.map`,
  {name}`Functor.discard_tickRead`, {name}`Functor.mapRev_tickRead`.
- A closed property from every state ({name}`FVM.TickRead.closed`), so the loops' rules
  {name}`FVM.TickRead.forIn`, {name}`FVM.TickRead.forIn_array`, {name}`FVM.TickRead.forIn_range`,
  {name}`FVM.TickRead.mapM` and {name}`FVM.TickRead.foldlM` follow from
  {name}`FVM.SemM.Closed`'s.

Tests: `FVM.Tests.Core.Effects.TickRead` shows that two choices, a loop of choices and a handled
error read their oracles at their counters, and that a computation that reads `o.int 5` through
{name MonadReader.read}`read` does not.

{docstring FVM.TickReadAt}

## `FVM.Core.Effects.Rets`
%%%
tag := "effects-layer-fvmeffectsrets"
%%%

What a computation returns
({ref "effects-layer-reading-the-oracles-only-at-the-counters"}[Reading the oracles only at the
counters]).

- {name}`FVM.Rets`, {name}`FVM.Rets.pure`, {name}`FVM.Rets.throw`, {name}`FVM.Rets.bind_of`,
  {name}`FVM.Rets.bind`, {name}`FVM.Rets.map`.

Tests: `FVM.Tests.Core.Effects.Rets` bounds what two capped choices return, and what a continuation
returns from the bound on its first computation's value ({name FVM.Rets.bind_of}`Rets.bind_of`).

{docstring FVM.Rets}

## `FVM.Core.Effects.Replay`
%%%
tag := "effects-layer-fvmeffectsreplay"
%%%

A run repeated at the answers it read ({ref "effects-layer-replaying-a-run"}[Replaying a run]).

- {name}`FVM.SemM.run_mapM_choose`: a sequence of choices returns {name}`FVM.Orc.reads` and advances
  the counters by {name}`FVM.Ticks.bumps`; {name}`FVM.SemM.run_replicate_chooseInt_ofList`: from
  counters at 0, internal choices at `Orc.ofList int env` return `int`.
- {name}`FVM.TickReadAt.replay`: a halted run that reads its oracles at its counters is the same
  run at the replay of its oracles; {name}`FVM.TickReadAt.ofList`, the same at any two lists that
  agree with its oracles at the indices it read.

Tests: `FVM.Tests.Core.Effects.Replay`: choices of mixed kinds read their oracles in order, internal
choices at {name}`FVM.Orc.ofList` return its list, and a computation that reads an environment
answer and then as many internal choices as it says runs the same at the replay of its oracles and
at the two lists of the answers it read.

{docstring FVM.SemM.run_mapM_choose}

{docstring FVM.TickReadAt.replay}

{docstring FVM.TickReadAt.ofList}

## `FVM.Core.Effects.Contracts`
%%%
tag := "effects-layer-fvmeffectscontracts"
%%%

Contracts on the semantic monad ({ref "effects-layer-contracts-at-a-call-site"}[Contracts at a
call site]).

- A contract as a call-site specification: {name}`FVM.SemM.spec_of_contract`, and the relational
  form {name}`FVM.SemM.spec_of_contract_rel`.
- Two contracts of one program, from a start that meets their common precondition: a total contract
  that allows no outcome and pins the result forces, at that result, the postcondition of every
  other contract that reads only the result ({name}`FVM.SemM.total_forces_at`); a total contract
  under which every run ends in an outcome refutes every contract that allows no outcome
  ({name}`FVM.SemM.outcome_refutes_at`).
- {name}`FVM.SemM.runBM_partial_entry`: the logic layer's rule for a graph from its entry
  ({ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]), on {name FVM.SemM}`SemM` with
  partial correctness: its side condition `divOK` is met on the trace base
  ({name}`FVM.divOK_partial`).

Tests: `FVM.Tests.Core.Effects.Contracts`: the relational contract of a function that adds one and
keeps the state, registered as a call-site specification, lets `vcgen` prove a caller of two calls
without unfolding the callee, the state fact surviving both calls; the non-relational form gives a
caller the result alone; a total contract forces another contract's postcondition at its result,
and a program that always ends in an outcome has no contract that allows none.

{docstring FVM.SemM.spec_of_contract}

{docstring FVM.SemM.spec_of_contract_rel}

{docstring FVM.SemM.total_forces_at}

{docstring FVM.SemM.outcome_refutes_at}

## `FVM.Core.Effects.Exec`
%%%
tag := "effects-layer-fvmeffectsexec"
%%%

The executable run of a frame semantics at fixed oracles
({ref "effects-layer-the-executable-run"}[The executable run]).

- {name}`FVM.Exec.runCall`: a setup computation, then the machine in the driver
  {name}`FVM.Exec.loop` of the trace layer.
- {name}`FVM.Exec.runCall_done`: a finished run is the setup followed by the machine.

Tests: `FVM.Tests.Core.Effects.Exec`: a recursive frame semantics run to its end, out of fuel, and
from a setup that raises an outcome; a finished run is the run of the big-step call.

{docstring FVM.Exec.runCall}

{docstring FVM.Exec.runCall_done}

## `FVM.Core.Effects.SafeRun`
%%%
tag := "effects-layer-fvmeffectssaferun"
%%%

A safe run of the machine at every oracle, and the routes to it from a weakest precondition on the
big step ({ref "effects-layer-safe-runs"}[Safe runs]).

- {name}`FVM.SafeRun` `F bad owes owesReturn leaves x₀ prog stay exempt`: no halt with a bad
  outcome, no quiet divergence of an activation that owes progress in the region of that
  requirement (the direct reading of the excuse; `prog`, the steps that count as progress though
  they emit nothing, none by default; `stay`, the region, by default the whole activation;
  `exempt`, the activations that excuse their caller, by default those that owe no progress), no
  activation that owes a return and does not return.
- {name}`FVM.safeRun_default_iff`: under the default region and exemption, no activation that owes
  progress diverges quietly; {name}`FVM.safeRun_prog_default_iff`: under every default, no
  activation that owes progress diverges silently. The defaults are named
  {name}`FVM.SafeRun.defaultProg`, {name}`FVM.SafeRun.defaultStay` and
  {name}`FVM.SafeRun.defaultExempt`.
- {name}`FVM.SafeRun.mono_prog`: the more steps count, the weaker the requirement;
  {name}`FVM.SafeRun.mono_stay`: the narrower the region, the weaker the requirement;
  {name}`FVM.SafeRun.mono_exempt`: the fewer activations are exempt, the stronger the claim.
- {name}`FVM.SafeRun.of_wp_total`: from a total-correctness `wp`, through the trace layer's
  {name}`FVM.SemT.callBig_halts_of_wp_total` at each oracle and {name}`FVM.TStep.halts_unique`.
- {name}`FVM.SafeRun.of_wp`: from a `wp` with the divergence postcondition
  {name FVM.DivPost.eventful}`DivPost.eventful`, the return requirement given apart.
- Both routes, and {name}`FVM.SafeRun.of_terminates`, hold for every `prog`, `stay` and `exempt`.

Tests: `FVM.Tests.Core.Effects.SafeRun`: a frame semantics whose calls end in an allowed outcome, a
bad one, or a result; the first is safe by the total route, for every `prog`, the last by the
second route, and the bad one is not safe. Then a loop that spins silently through two states, in
an activation that owes progress and no return: a safe run when the step from one of the two counts
as progress, and not under the default. Read as an inner loop inside an outer one, the same spin is
safe when the requirement binds only the inner loop, and not when it binds the whole activation,
while a program stuck in the inner loop is not safe. Last, a caller that waits on a callee that
spins and owes no progress: safe by default, the callee being exempt, and not safe when no
activation is exempt.

{docstring FVM.SafeRun}

{docstring FVM.safeRun_default_iff}

{docstring FVM.SafeRun.mono_prog}

{docstring FVM.SafeRun.mono_stay}

{docstring FVM.SafeRun.mono_exempt}

{docstring FVM.SafeRun.of_wp_total}

{docstring FVM.SafeRun.of_wp}

## `FVM.Core.Effects.Terminates`
%%%
tag := "effects-layer-fvmeffectsterminates"
%%%

Termination of the machine at every oracle, its relations to total correctness, divergence and safe
runs, and its refutation at one oracle ({ref "effects-layer-proving-termination"}[Proving
termination]).

- {name}`FVM.BadOutcome` `bad`: the ends with an outcome that `bad` picks, decidable when `bad` is,
  with {name}`FVM.BadOutcome.mono`; {name}`FVM.Terminates` `F bad x₀`; {name}`FVM.Terminates.mono`.
- Total correctness: {name}`FVM.Terminates.of_wp_total`, {name}`FVM.Terminates.of_triple`,
  {name}`FVM.Terminates.wp_total`, {name}`FVM.terminates_iff_wp_total`; at one oracle, from any
  history: {name}`FVM.machineStep_terminates_of_wp_total`,
  {name}`FVM.wp_total_of_machineStep_terminates`, {name}`FVM.machineStep_terminates_iff_wp_total`.
- Divergence: {name}`FVM.terminates_iff_not_diverges`; refutations at one oracle,
  {name}`FVM.not_terminates_of_halts`, {name}`FVM.not_terminates_of_diverges`,
  {name}`FVM.not_terminates_of_check_bad`, {name}`FVM.not_terminates_of_check_lasso`.
- Safe runs: {name}`FVM.SafeRun.of_terminates`.

Tests: `FVM.Tests.Core.Effects.Terminates`: small frame semantics whose termination is proved from
a total triple of the call: a counting loop, a loop bounded by a choice, a recursion on a choice
with a lexicographic measure on calls, and a two-phase loop whose inner counter the oracle resets,
at the lexicographic order; then refutations at one oracle: two loops that never end, one silent
and one emitting, by a lasso; a program that ends with undefined behaviour at one oracle; and a
loop that allocates until the memory runs out, which terminates when that outcome is allowed, by a
check with the oracle left as a variable, and does not when it is bad. The relations: total
correctness from a terminating call, also at one oracle from a history in both directions, and a
safe run.

{docstring FVM.BadOutcome}

{docstring FVM.Terminates}

{docstring FVM.terminates_iff_wp_total}

{docstring FVM.Terminates.of_triple}

{docstring FVM.terminates_iff_not_diverges}

{docstring FVM.not_terminates_of_check_lasso}

{docstring FVM.SafeRun.of_terminates}

## `FVM.Core.Effects.TerminatesAfter`
%%%
tag := "effects-layer-fvmeffectsterminatesafter"
%%%

Termination of a program that runs a setup computation, then the machine from the call it
returns, at every oracle: its reading on the setup's run, its relation to `Terminates` and to total
correctness, and its refutation and check at one oracle
({ref "effects-layer-proving-termination"}[Proving termination]).

- {name}`FVM.TerminatesAfter` `F bad setup s₀`; {name}`FVM.terminatesAfter_iff`,
  {name}`FVM.terminatesAfter_pure`, {name}`FVM.TerminatesAfter.of_terminates`,
  {name}`FVM.TerminatesAfter.mono`.
- Total correctness: {name}`FVM.TerminatesAfter.of_triple`,
  {name}`FVM.terminatesAfter_iff_wp_total`.
- Refutations at one oracle: {name}`FVM.not_terminatesAfter_of_setup_div`,
  {name}`FVM.not_terminatesAfter_of_setup_bad`, {name}`FVM.not_terminatesAfter_of_halts`,
  {name}`FVM.not_terminatesAfter_of_diverges`; the check {name}`FVM.checkAfter`, with
  {name}`FVM.not_terminatesAfter_of_check_bad`, {name}`FVM.not_terminatesAfter_of_check_lasso` and
  {name}`FVM.TerminatesAfter.of_check`.
- From a start stack (the forms listed before are these on the empty stack):
  {name}`FVM.TerminatesAfterFrom`, {name}`FVM.terminatesAfterFrom_nil`,
  {name}`FVM.terminatesAfterFrom_iff`, {name}`FVM.terminatesAfterFrom_pure`,
  {name}`FVM.TerminatesAfterFrom.mono`, {name}`FVM.TerminatesAfterFrom.of_terminates`,
  {name}`FVM.not_terminatesAfterFrom_of_setup_div`,
  {name}`FVM.not_terminatesAfterFrom_of_setup_bad`, {name}`FVM.not_terminatesAfterFrom_of_halts`,
  {name}`FVM.not_terminatesAfterFrom_of_diverges`, {name}`FVM.checkAfterFrom`,
  {name}`FVM.checkAfterFrom_nil`, {name}`FVM.not_terminatesAfterFrom_of_check_bad`,
  {name}`FVM.not_terminatesAfterFrom_of_check_lasso`, {name}`FVM.TerminatesAfterFrom.of_check`.

Tests: `FVM.Tests.Core.Effects.TerminatesAfter`: a countdown from the first call's argument after
a setup that chooses the argument and takes a heap block, proved from two total triples and from
`Terminates` of each call, read on the setup's run, as total correctness of the setup followed by
the call, and with fewer outcomes counted bad; a setup that runs a function of the program, as a
constructor does, proved also from a total triple of the setup followed by the call; a setup that
only returns a call, both ways, and on the setup's run. Then checks and refutations at one oracle:
a setup that ends with undefined behaviour at one oracle; a setup that allocates five blocks in a
heap of four, which terminates when that outcome is allowed, by checks with the oracle left as a
variable, and does not when it is bad; a setup that diverges; a call that ends with undefined
behaviour after the setup, and one that diverges; a countdown that stalls, whose check after the
setup halts well from one start and finds a lasso from another; and the same countdown choosing
its start in the call, after a setup that chooses too: at the same oracle, the call reads the
answer after the setup's, so the order of the two answers decides between a lasso and a good end.
Then, from a start stack, the countdown above a root frame, by checks with the oracle left as a
variable and from `Terminates` of the call, refuted at one oracle; above a root that stalls once
resumed, a lasso that the empty stack does not have; and the empty stack's forms.

{docstring FVM.TerminatesAfter}

{docstring FVM.terminatesAfter_iff}

{docstring FVM.TerminatesAfter.of_triple}

{docstring FVM.terminatesAfter_iff_wp_total}

{docstring FVM.checkAfter}

## `FVM.Core.Effects.SafeAfter`
%%%
tag := "effects-layer-fvmeffectssafeafter"
%%%

Safety of a program that runs a setup computation, then the machine from the call it returns above
a start stack, at every oracle: the invariant rule, runs within a budget as a case of it, and its
refutation and search at one oracle ({ref "effects-layer-safety-after-a-setup"}[Safety after a
setup]).

- {name}`FVM.SafeAfter` `F G setup st₀ s₀`; {name}`FVM.safeAfter_pure`,
  {name}`FVM.SafeAfter.mono`, {name}`FVM.safeAfter_and`, {name}`FVM.SemM.machineStep_inl_iff`.
- The invariant rule: {name}`FVM.SafeAfter.of_inv`, exact by {name}`FVM.safeAfter_iff_inv`; from a
  triple of the setup, {name}`FVM.SafeAfter.of_triple`.
- Runs within a budget: {name}`FVM.SemM.runWithin_iff_always`.
- Refutations and the search at one oracle: {name}`FVM.not_safeAfter_of_star`,
  {name}`FVM.findReachAfter`, {name}`FVM.not_safeAfter_of_findReachAfter`,
  {name}`FVM.SafeAfter.of_findReachAfter`.

Tests: `FVM.Tests.Core.Effects.SafeAfter`: an entry that returns its argument to a root frame on the
start stack; after a setup that takes a heap block, every configuration has one block in use, by the
invariant rule, as a run within the budget `1` and from a setup that only returns a call; the search
for the root frame running with a given result hits at one oracle and only above the root, is clear
elsewhere and on the empty stack, and, with the oracle left as a variable, proves safety after a
setup that reads no oracle.

{docstring FVM.SafeAfter}

{docstring FVM.SafeAfter.of_inv}

{docstring FVM.SemM.runWithin_iff_always}

{docstring FVM.findReachAfter}

## `FVM.Core.Effects.BudgetRel`
%%%
tag := "effects-layer-fvmeffectsbudgetrel"
%%%

FVM's budget theory: one computation under a budget and unbounded
({ref "effects-layer-one-computation-under-two-budgets"}[One computation under two budgets]),
and what it gives on runs ({ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]).

- {name}`FVM.SemM.PeakMono` `peak x`, with {name}`FVM.SemM.peakMono_pure`,
  {name}`FVM.SemM.peakMono_throw`, {name}`FVM.SemM.peakMono_emit`, {name}`FVM.SemM.peakMono_bind`
  and {name}`FVM.SemM.peakMono_map`.
- {name}`FVM.SemM.Overflow`, with {name}`FVM.SemM.overflow_error`, {name}`FVM.SemM.not_overflow_ok`
  and {name}`FVM.SemM.not_overflow_eq`.
- {name}`FVM.SemM.BudgetRel` `peak over b x x'`, with its fields
  {name FVM.SemM.BudgetRel.complete}`complete` and {name FVM.SemM.BudgetRel.sound}`sound`;
  {name}`FVM.SemM.BudgetRel.mk_ne` and {name}`FVM.SemM.BudgetRel.sound_of_ne` for one overflow
  outcome.
- Rules: {name}`FVM.SemM.BudgetRel.refl`, {name}`FVM.SemM.BudgetRel.bind_same`,
  {name}`FVM.SemM.BudgetRel.bind`, {name}`FVM.SemM.BudgetRel.bind_pure`,
  {name}`FVM.SemM.BudgetRel.map`, {name}`FVM.SemM.BudgetRel.ite` and
  {name}`FVM.SemM.BudgetRel.dite`. Registered `@[semwalk]`:
  {name FVM.SemM.BudgetRel.refl}`refl`, {name FVM.SemM.BudgetRel.bind_same}`bind_same`,
  {name FVM.SemM.BudgetRel.map}`map`, {name FVM.SemM.BudgetRel.ite}`ite` and
  {name FVM.SemM.BudgetRel.dite}`dite`.
- One machine step: {name}`FVM.SemM.BudgetRel.resSt`, {name}`FVM.SemM.BudgetRel.resSt_route`,
  {name}`FVM.SemM.BudgetRel.machineStep_complete`, {name}`FVM.SemM.BudgetRel.machineStep_sound`,
  {name}`FVM.SemM.BudgetRel.machineStep_eq_or_overflow` and
  {name}`FVM.SemM.BudgetRel.machineStep_peak`.
- Runs: {name}`FVM.SemM.RunWithin`, with {name}`FVM.SemM.RunWithin.of_peakMono` and
  {name}`FVM.SemM.RunWithin.of_inv`; the cases
  {name}`FVM.SemM.BudgetRel.runM_cases` and {name}`FVM.SemM.BudgetRel.callBig_cases`;
  {name}`FVM.SemM.BudgetRel.callBig_sound` and {name}`FVM.SemM.BudgetRel.callBig_div`; contracts,
  {name}`FVM.SemM.BudgetRel.callBig_triple_of_unbounded` and
  {name}`FVM.SemM.BudgetRel.callBig_triple_of_bounded`;
  completeness {name}`FVM.SemM.BudgetRel.runM_complete` and
  {name}`FVM.SemM.BudgetRel.callBig_complete`; on step sequences
  {name}`FVM.SemM.BudgetRel.agreeOn_of_within` and {name}`FVM.SemM.BudgetRel.agreeOn_of_noOverflow`;
  the relation itself, {name}`FVM.SemM.BudgetRel.runM_rel` and
  {name}`FVM.SemM.BudgetRel.callBig_rel`.

Tests: `FVM.Tests.Core.Effects.BudgetRel`: a step that charges a stack budget, emits, and releases
what it charged, related under the budget to its unbounded version by the rules and by the walker,
with the pair the walker cannot relate, two different charges, closed by the charge's own lemma;
soundness in the form `≠`; completeness at one run; and one machine step. Then the toy language of
the machine tests with a stack budget charged at each push: its machine steps related within the
budget, and the theorems on its calls; and a run within the budget by an invariant.

{docstring FVM.SemM.PeakMono}

{docstring FVM.SemM.BudgetRel}

{docstring FVM.SemM.BudgetRel.bind_same}

{docstring FVM.SemM.BudgetRel.bind}

{docstring FVM.SemM.BudgetRel.machineStep_complete}

{docstring FVM.SemM.BudgetRel.machineStep_sound}

{docstring FVM.SemM.RunWithin}

{docstring FVM.SemM.RunWithin.of_inv}

{docstring FVM.SemM.BudgetRel.runM_cases}

{docstring FVM.SemM.BudgetRel.runM_complete}

{docstring FVM.SemM.BudgetRel.agreeOn_of_within}

{docstring FVM.SemM.BudgetRel.runM_rel}

## `FVM.Core.Effects.EnvFrame`
%%%
tag := "effects-layer-fvmeffectsenvframe"
%%%

Environment frames ({ref "effects-layer-environment-frames"}[Environment frames]).

The actions are listed with what each does in {ref "effects-layer-environment-actions"}[Environment
actions]; an answer `k` names the action of rank `k % 6` ({name}`FVM.EnvAct.ofAnswer`). When the
fallback is allowed or {name FVM.EnvAct.none}`none`, every action that the decoder gives is allowed
or {name FVM.EnvAct.none}`none` ({name}`FVM.EnvAct.decode_allowed`), and
{name FVM.EnvAct.none}`none` comes only from the fallback ({name}`FVM.EnvAct.decode_none`).

The hooks of an environment model ({name}`FVM.EnvModel`,
{ref "effects-layer-the-environment-model"}[The environment model]):

- the effect on memory, or none ({name FVM.EnvModel.effect}`effect`), and the outcome of a step
  when it is none, after the boundary checks of the frame's first step
  ({name FVM.EnvModel.unsupported}`unsupported`, {name}`FVM.EnvModel.step_unsupported`; at once
  for a started frame, {name}`FVM.EnvModel.step_unsupported_started`);
- the allowed set and its fallback;
- the boundary checks, the language's checks of the arguments when the frame takes its first step;
- the functions that the environment may call back, the callback targets; a callback picks one of
  them ({name}`FVM.EnvModel.target_mem`), and every one of them for some answer
  ({name}`FVM.EnvModel.target_onto`);
- the values that answers stand for: a result, the call of a callback;
- the outcomes of an abnormal end ({name FVM.EnvModel.abort}`abort`) and of an answer with no
  allowed action and no fallback ({name FVM.EnvModel.noAction}`noAction`), and the result when an
  exception leaves the call ({name FVM.EnvModel.unwind}`unwind`);
- exit processing, what the language does before the program ends with a status;
- what a callback's result does to the environment.

At a model, once its fallback is allowed ({name FVM.EnvModel.FallbackOk}`FallbackOk`), every
decoded action but {name FVM.EnvAct.none}`none` is allowed ({name}`FVM.EnvModel.decode_allowed`);
if moreover a callback needs a target ({name FVM.EnvModel.CallNeedsTarget}`CallNeedsTarget`), a
callback always has one ({name}`FVM.EnvModel.decode_callback`). The step reads its answer after the
memory effect ({name}`FVM.EnvModel.step_run`).

- {name}`FVM.EnvAct`, with {name}`FVM.EnvAct.ofAnswer`, {name}`FVM.EnvAct.ofAnswer_ne_none` and
  {name}`FVM.EnvAct.ofAnswer_onto`; the decoder {name}`FVM.EnvAct.decode`, with
  {name}`FVM.EnvAct.decode_cases`, {name}`FVM.EnvAct.decode_allowed`,
  {name}`FVM.EnvAct.decode_none`, {name}`FVM.EnvAct.decode_ne` and {name}`FVM.EnvAct.decode_onto`.
- {name}`FVM.EnvModel` `ε σ E F Fr C R T`, the hooks; {name}`FVM.EnvModel.FallbackOk` and
  {name}`FVM.EnvModel.CallNeedsTarget`; the decoder at a model, {name}`FVM.EnvModel.decode`, with
  {name}`FVM.EnvModel.decode_allowed`, {name}`FVM.EnvModel.decode_none`,
  {name}`FVM.EnvModel.decode_ne`, {name}`FVM.EnvModel.decode_onto` and
  {name}`FVM.EnvModel.decode_callback`; {name}`FVM.EnvModel.target`, with
  {name}`FVM.EnvModel.target_mem`, {name}`FVM.EnvModel.target_of_lt` and
  {name}`FVM.EnvModel.target_onto`.
- The resume: {name}`FVM.EnvModel.resume`, {name}`FVM.EnvModel.resume_of_not_exiting`,
  {name}`FVM.EnvModel.resume_of_exiting`.
- The step: {name}`FVM.EnvModel.act`, {name}`FVM.EnvModel.step`, {name}`FVM.EnvModel.prepare`; the
  action of each kind, `@[simp]`, {name}`FVM.EnvModel.act_ret` to {name}`FVM.EnvModel.act_none`;
  {name}`FVM.EnvModel.step_unsupported`, {name}`FVM.EnvModel.step_unsupported_started`,
  {name}`FVM.EnvModel.step_eq`, {name}`FVM.EnvModel.step_run`.

Tests: `FVM.Tests.Core.Effects.EnvFrame` decodes answers on two allowed sets, then gives host calls
over a toy memory as an environment model: a host call may rewrite the whole memory, return, call
the program back, spin, abort or end the program, as its declaration allows. A program whose main
function calls the host is run by the big step and by the machine, with the same result at each
answer list, and the decoder's theorems are applied at the model. On a state that does not give the
host the whole memory, a call with the wrong number of arguments ends with its boundary check's
outcome, not as unsupported.

{docstring FVM.EnvAct}

{docstring FVM.EnvAct.decode}

{docstring FVM.EnvAct.decode_onto}

{docstring FVM.EnvModel}

{docstring FVM.EnvModel.step}

{docstring FVM.EnvModel.step_eq}

{docstring FVM.EnvModel.resume}

## `FVM.Core.Effects.Walk.Registry`
%%%
tag := "effects-layer-fvmeffectswalkregistry"
%%%

The walker and its registry ({ref "effects-layer-the-registry"}[The registry]).

- The registry: {name}`FVM.Walk.Entry`, {name}`FVM.Walk.Rules`, {name}`FVM.Walk.specificity` and
  {name}`FVM.Walk.walkExt`, filled by the attribute `@[semwalk]` (`@[semwalk low]` for a last
  resort), which reads a lemma's statement only ({name}`FVM.Walk.mkLemmaConst`,
  {name}`FVM.Walk.lemmaKeys`).
- Lookup: {name}`FVM.Walk.candidates`, by matching, and {name}`FVM.Walk.candidatesUnify`, by
  unification; {name}`FVM.Walk.introAll`, {name}`FVM.Walk.step`.
- The tactics `semwalk` and `semwalk_last` (elaborated by {name}`FVM.Walk.evalSemwalkLast`), each
  with an optional discharger `(disch := tac)`, and `semwalk_step`, which applies one rule.

Tests: `FVM.Tests.Core.Effects.Walk.Registry`, on a property of binary trees apart from any monad:
rules applied backwards, the most specific first; a last resort that is no rule; a split kept only
when the walk closes what it leaves; and `semwalk_last`, which keeps the other open goals.

{docstring FVM.Walk.Entry}

{docstring FVM.Walk.Rules}

{docstring FVM.Walk.candidates}

{docstring FVM.Walk.step}

### The registry
%%%
tag := "effects-layer-the-registry"
%%%

The walker reads its rules from one registry, the attribute `@[semwalk]`: a discrimination tree
over the conclusions of the registered lemmas, whose key starts with the property and goes on with
the definition. A goal finds its rules by one lookup, whatever the number of lemmas, and the walk
tries the most specific first. A lemma registered as `@[semwalk low]` is a _last resort_: tried
after every rule, hypothesis, `split` and `dsimp only`, and kept only if the walk then closes every
goal it leaves. The splitting of a product and the introduction of a guard are last resorts, so a
product is split at a leaf that each component closes, and stays whole at a goal the walk cannot
take apart.

*Design.* Registration reads only a lemma's statement, never its proof, and the walker instantiates
a lemma from its statement too. So a lemma registered after another one's proof has started does not
wait for that proof, and the proofs of a language's definitions elaborate in parallel. Leaves
written as alternatives of a tactic macro would each define a macro after a lemma, and so wait for
its proof. The registry imports the parts of `Lean` it uses, not `Lean` itself, since every module
that walks imports it.

## `FVM.Core.Effects.Walk.Index`
%%%
tag := "effects-layer-fvmeffectswalkindex"
%%%

The walk with a computed index ({ref "effects-layer-a-computed-index"}[A computed index]).

- {name}`FVM.Walk.stepIdx`: a rule looked up by unification when the goal's index is not known,
  by matching otherwise.
- The tactics `semwalk_idx`, `semwalk_idx_step`, `semwalk_idx_closed` and `semwalk_idx_last`
  (elaborated by {name}`FVM.Walk.evalSemwalkIdxLast`).

Tests: `FVM.Tests.Core.Effects.Walk.Index`: a bound on the events a run emits, proved of each of a
few definitions by one walk: binds whose first part is synthesised, branches in and out of `do`
blocks, and a `match`; a bound too small fails; and a `match` as the first part of a bind, and a
known index of the exact rule's form, which need the residual rule applied by hand.

{docstring FVM.Walk.stepIdx}

### A computed index
%%%
tag := "effects-layer-a-computed-index"
%%%

Some properties carry a _computed index_, a value that the proof computes from the code: a bound
on the number of events a run emits, or the shape of what it appends to a log. Such a property
`P n x` is proved by computing, for each part of the code, its computed index. The property says how
the indices combine, through its rules; for the bound on events, the index of a bind is the sum of
its parts' indices, that of a branch the maximum of its branches', and what is left of a bound `n`
after a part of bound `a` is `n - a`. `semwalk_idx` is the walker with that computation, from rules
of three shapes:

- _exact_ rules, whose conclusion computes the index from the premises' (the sum at a bind, the
  maximum at a branch), and the leaves, one per definition;
- a _residual_ rule at a bind, which checks the rest of the code at what is left of a known index
  after the first part;
- a monotonicity rule, the last resort, which proves `P n x` from `P a x` and leaves the
  comparison `a ≤ n` to the discharger.

A goal whose computed index is not known yet is _synthesised_: its rules are looked up by
unification, and an exact rule or a leaf assigns the index. A goal whose computed index is known is
_checked_: its rules are looked up by matching, and the first that applies is kept. At a bind whose
index is known, the residual rule synthesises the index of the first part and checks the rest at
what is left.

*Limits.* A branch is joined, by the maximum for the bound on events, only in a synthesised part,
the first part of a bind, and only where an exact rule says how: a `match` there is not split, and
is left open. A known index of an exact rule's form, such as a sum, is split as written, which may
leave a goal that the residual rule would close.

## `FVM.Core.Effects.Walk`
%%%
tag := "effects-layer-fvmeffectswalk"
%%%

The closure kit on {name FVM.SemM}`SemM` ({ref "effects-layer-closed-properties"}[Closed
properties]). The kit's properties, and where their rules are registered; all are closed but the
reading at the counters from one state, whose form from every state is closed
({name}`FVM.TickRead.closed`) and takes its rules for the loops from there:

:::table +header
*
  * property
  * what it says of `x`
  * rules
*
  * {name}`FVM.SemM.NoDiv` `x o`
  * no run at the oracles `o` diverges
  * `FVM.Core.Effects.Walk`
*
  * {name}`FVM.SemM.NoThrowAt` `Over x o`
  * no run at the oracles `o` ends in an outcome that `Over` picks
  * `FVM.Core.Effects.Walk`, with {name}`FVM.SemM.ExNoThrow` for an `Except ε` result
*
  * {name}`FVM.Fixes` `f x`
  * every run that ends keeps `f` of the state
  * `FVM.Core.Effects.Fixes`
*
  * {name}`FVM.TickReadAt` `x s`
  * from `s`, `x` reads its oracles at its counters
  * `FVM.Core.Effects.TickReadWalk`
*
  * {name}`FVM.SemM.Reloc` `x`
  * `x` is relocatable
  * `FVM.Core.Choice.RelocWalk`
:::

The structural rules of a closed property, from its two laws: {name}`FVM.SemM.Closed.map` and the
lemmas beside it in `FVM.Core.Effects.Monad`. {name FVM.SemM.NoThrowAt}`NoThrowAt` treats two
commands specially: a `throw e` is a leaf when `¬ Over e`, a side goal for the discharger, and a
handler catches every outcome of the computation it guards, so only the handler's own outcomes count
({name}`FVM.SemM.noThrowAt_tryCatch`). At a leaf, the walk splits a product into its components
({name}`FVM.SemM.Both.intro`) and introduces a guard's hypothesis ({name}`FVM.SemM.Guard.intro`),
as last resorts ({ref "effects-layer-the-registry"}[The registry]).

- The runs of the state commands: {name}`FVM.SemM.run_get`, {name}`FVM.SemM.run_set`,
  {name}`FVM.SemM.run_modify`, {name}`FVM.SemM.run_liftExcept`.
- {name}`FVM.SemM.Both` and {name}`FVM.SemM.Guard`, closed ({name}`FVM.SemM.Both.closed`,
  {name}`FVM.SemM.Guard.closed`), with {name}`FVM.SemM.Both.intro`, {name}`FVM.SemM.Both.left`,
  {name}`FVM.SemM.Both.right`, {name}`FVM.SemM.Guard.intro`, {name}`FVM.SemM.Guard.elim`, and the
  rules {name}`FVM.SemM.both_bind` to {name}`FVM.SemM.guard_foldlM`, registered.
- No divergence: {name}`FVM.SemM.noDiv_closed`, and the registered rules of the commands, such as
  {name}`FVM.SemM.noDiv_get`, {name}`FVM.SemM.noDiv_choose` and {name}`FVM.SemM.noDiv_tryCatch`.
- No outcome of a kind: {name}`FVM.SemM.NoThrowAt` and {name}`FVM.SemM.ExNoThrow`,
  {name}`FVM.SemM.noThrowAt_closed`, and the registered rules, such as
  {name}`FVM.SemM.noThrowAt_throw`, {name}`FVM.SemM.noThrowAt_tryCatch` and
  {name}`FVM.SemM.noThrowAt_liftExcept`; {name}`FVM.SemM.exNoThrow_mapError`, not registered.

Tests: `FVM.Tests.Core.Effects.Walk`: no divergence of a small program from its registered leaves,
two of them slow, so that their proofs can elaborate in parallel; a product of no divergence and a
guarded {name FVM.SemM.NoThrowAt}`NoThrowAt`, split at the leaves, and left whole where a component
fails; a loop, a lifted result and a handler.

{docstring FVM.SemM.Both}

{docstring FVM.SemM.Guard}

{docstring FVM.SemM.NoThrowAt}

{docstring FVM.SemM.ExNoThrow}

{docstring FVM.SemM.noThrowAt_tryCatch}

## `FVM.Core.Effects.TickReadWalk`
%%%
tag := "effects-layer-fvmeffectswalktickread"
%%%

The rules of {name}`FVM.TickReadAt` registered for the walker
({ref "effects-layer-closed-properties"}[Closed properties]), with the forms that `do` blocks
write: {name}`FVM.TickReadAt.throwThe`, {name}`FVM.TickReadAt.getThe`,
{name}`FVM.TickReadAt.getOf`, {name}`FVM.TickReadAt.setOf` and {name}`FVM.TickReadAt.modifyThe`.
{name FVM.TickRead}`TickRead` unfolds to {name FVM.TickReadAt}`TickReadAt` at every state, so a
language's lemma `TickRead (X ..)` closes the walk's goal `TickReadAt (X ..) s` at any state. The
module sits beside `FVM.Core.Effects.TickRead` because it imports the walker.

Tests: `FVM.Tests.Core.Effects.TickReadWalk`: one walk of a definition with {name}`getThe`,
{name}`modifyThe`, {name}`throwThe` under a handler, a lifted result, loops over a list and a range,
{name}`List.mapM` and an event, and a registered leaf stated as {name FVM.TickRead}`TickRead`.

{docstring FVM.TickReadAt.setOf}

## `FVM.Core.Effects.Fixes`
%%%
tag := "effects-layer-fvmeffectsfixes"
%%%

What a computation keeps of the state ({ref "effects-layer-keeping-part-of-the-state"}[Keeping part
of the state]), and the invariants it keeps, along the machine too
({ref "effects-layer-keeping-an-invariant"}[Keeping an invariant]).

- {name}`FVM.Fixes` `f x`, irreducible, with {name}`FVM.Fixes.run` and {name}`FVM.Fixes.of_run`.
- Its rules, registered: {name}`FVM.Fixes.pure'`, {name}`FVM.Fixes.throw'`, {name}`FVM.Fixes.bind`,
  {name}`FVM.Fixes.map`, {name}`FVM.Fixes.get'`, {name}`FVM.Fixes.set'`, {name}`FVM.Fixes.modify'`,
  {name}`FVM.Fixes.emit'`, {name}`FVM.Fixes.choose'`, {name}`FVM.Fixes.liftExcept'`,
  {name}`FVM.Fixes.tryCatch'`, the loops, and the others of the attribute's list;
  {name}`FVM.Fixes.closed`; {name}`FVM.Fixes.comp`; {name}`FVM.Fixes.ite'` and
  {name}`FVM.Fixes.dite'`, not registered.
- {name}`FVM.FixesFrom` `f v x`, with {name}`FVM.FixesFrom.of_fixes`,
  {name}`FVM.FixesFrom.to_fixes`, {name}`FVM.FixesFrom.bind`, {name}`FVM.FixesFrom.get_bind` and
  {name}`FVM.FixesFrom.set'`.
- {name}`FVM.SemM.Preserves` `P x`, with {name}`FVM.SemM.Preserves.pure'`,
  {name}`FVM.SemM.Preserves.throw'`, {name}`FVM.SemM.Preserves.bind`,
  {name}`FVM.SemM.Preserves.map`, {name}`FVM.SemM.Preserves.get'`,
  {name}`FVM.SemM.Preserves.get_bind`, {name}`FVM.SemM.Preserves.set'`,
  {name}`FVM.SemM.Preserves.modify'`, {name}`FVM.SemM.Preserves.closed`,
  {name}`FVM.SemM.Preserves.of_fixes` and {name}`FVM.FixesFrom.preserves`; along the machine,
  {name}`FVM.SemM.Preserves.mstep`, {name}`FVM.SemM.Preserves.machineStep`,
  {name}`FVM.SemM.Preserves.machineStep_end`, {name}`FVM.SemM.Preserves.star` and
  {name}`FVM.SemM.Preserves.halts`.

Tests: `FVM.Tests.Core.Effects.Fixes`: a computation over two counters that counts in the first
keeps the second, by one walk; so does every function of the second; and a {name}`modify` of the
second does not keep it. The invariant "the first counter is at most the second" is kept by the
primitives of a toy frame semantics, so along every run of its machine; a
{name MonadStateOf.set}`set` outside it does not keep it.

{docstring FVM.Fixes}

{docstring FVM.Fixes.comp}

{docstring FVM.Fixes.choose'}

{docstring FVM.FixesFrom}

{docstring FVM.FixesFrom.get_bind}

{docstring FVM.SemM.Preserves}

{docstring FVM.SemM.Preserves.mstep}

{docstring FVM.SemM.Preserves.star}

## Using the effects layer
%%%
tag := "effects-layer-using-the-effects-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * outcomes `ε`, a state `σ` with counters, events `E`
  * the semantic monad, with every type class of the lower layers but the result views, and choices
    from two oracles
  * {name}`FVM.SemM`, {name}`FVM.HasTicks`, {name}`FVM.choose`; instance search
*
  * a triple of the erased program over {name FVM.LogM}`LogM`
  * the triple over {name FVM.SemM}`SemM`, with a divergence postcondition that ignores the trace
  * {name}`FVM.SemM.triple_erase_iff`, {name}`FVM.SemM.triple_of_erase`
*
  * a theorem about runs on {name FVM.SemB}`SemB` or {name FVM.SemT}`SemT`: adequacy, bounded
    checks, time travel at fixed oracles
  * the theorem on {name FVM.SemM}`SemM`, at every oracle
  * the lift of {ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]
*
  * a frame semantics over {name FVM.SemM}`SemM`, and a walk of each primitive's body
  * the assumption of the trace layer's adequacy, at every oracle
  * `semwalk` on {name}`FVM.SemM.NoDiv`, for {name}`FVM.FrameSem.PrimsNoDivAll`, then
    {name}`FVM.FrameSem.PrimsNoDivAll.at`
*
  * a non-trivial specification that does not read the oracles, met at every oracle with the class
    of outcomes `isUB` excluded from the outcome postcondition
  * the same specification under the any-behaviour reading, for every environment oracle
  * {name}`FVM.SemM.behAny_iff_wp`
*
  * a contract that pins the result, or relates the final state to the start
  * a specification for `vcgen` at every call site
  * {name}`FVM.SemM.spec_of_contract`, {name}`FVM.SemM.spec_of_contract_rel`, the lemma they give
    registered with `@[spec]`
*
  * a halted run of a computation that reads its oracles at its counters
  * the same run at the answers it read, which compiled code replays from lists in time linear in
    their length
  * {name}`FVM.TickReadAt.replay`, {name}`FVM.TickReadAt.ofList`; in compiled code,
    {name}`FVM.Orc.ofList_eq_ofListArray`
*
  * a frame semantics whose primitives never diverge, the language's bad outcomes, the
    requirements of its activations, and a `wp` on the big step at every oracle
  * a safe run of the call: no bad outcome, no activation that owes progress and diverges silently,
    none that owes a return and fails to return
  * {name}`FVM.SafeRun.of_wp_total` from a total `wp`; {name}`FVM.SafeRun.of_wp` from a `wp` that
    rules out silent divergence, with the return requirement apart
*
  * a frame semantics whose primitives never diverge, the language's bad outcomes, and a total
    triple of a call whose outcome postcondition excludes the bad outcomes and whose precondition
    holds at the start at every oracle
  * termination: at every oracle the run ends, with no bad outcome
  * {name}`FVM.Terminates.of_triple`; exactly the total `wp`, {name}`FVM.terminates_iff_wp_total`
*
  * a frame semantics with decidable configurations, an oracle and fuel
  * a refutation of termination by a bad end or a lasso at that oracle
  * {name}`FVM.not_terminates_of_check_bad`, {name}`FVM.not_terminates_of_check_lasso`
*
  * a frame semantics, the language's bad outcomes, a setup computation and a start stack
  * termination after the setup at every oracle, from a total-correctness triple of the setup that
    gives termination from each call it returns, or from checks at every oracle; or its refutation
    at one oracle
  * {name}`FVM.TerminatesAfterFrom.of_terminates`; with decidable configurations, a check at each
    oracle, {name}`FVM.checkAfterFrom` with {name}`FVM.TerminatesAfterFrom.of_check`, and its
    refutations {name}`FVM.not_terminatesAfterFrom_of_check_bad`,
    {name}`FVM.not_terminatesAfterFrom_of_check_lasso`
*
  * a frame semantics, a setup computation, a start stack, and a property of configurations
  * safety after the setup: at every oracle, every configuration that the machine reaches from the
    call the setup returns meets the property
  * {name}`FVM.SafeAfter.of_inv`; a search at each oracle, {name}`FVM.findReachAfter` with
    {name}`FVM.SafeAfter.of_findReachAfter`, and its refutation
    {name}`FVM.not_safeAfter_of_findReachAfter`
*
  * a frame semantics, a setup computation, oracles and fuel
  * an executable run, which is the semantics' run when it finishes
  * {name}`FVM.Exec.runCall`, {name}`FVM.Exec.runCall_done`
*
  * a computation under a budget and its unbounded version, equal but at the charges
  * the two related, rule by rule or by `semwalk`
  * {name}`FVM.SemM.BudgetRel`, {name}`FVM.SemM.BudgetRel.bind`
*
  * two frame semantics, under a budget and unbounded, whose machine steps are related
  * at every oracle, the bounded call is the unbounded one or overflows after a prefix of its
    events; completeness of an unbounded run within the budget
  * {name}`FVM.SemM.BudgetRel.callBig_cases`, {name}`FVM.SemM.BudgetRel.callBig_complete`;
    when the unbounded machine steps keep the peak, {name}`FVM.SemM.BudgetRel.callBig_rel`
*
  * the same, and a triple of the unbounded call
  * the triple of the bounded call, an overflow allowed; conversely, a triple of the bounded call
    that excludes every overflow holds of the unbounded call
  * {name}`FVM.SemM.BudgetRel.callBig_triple_of_unbounded`,
    {name}`FVM.SemM.BudgetRel.callBig_triple_of_bounded`
*
  * a call to code outside the program, with hooks for its effect and its actions
  * its frame's step and resume, the action decoded from one environment answer
  * {name}`FVM.EnvModel`, {name}`FVM.EnvModel.step`, {name}`FVM.EnvModel.resume`
*
  * a property of computations that holds of {name Pure.pure}`pure` and passes through bind
  * its rules for maps, the loops over lists and arrays, {name}`List.mapM` and {name}`List.foldlM`
  * an instance of {name}`FVM.SemM.Closed`, then {name}`FVM.SemM.Closed.map` and the lemmas beside
    it
*
  * a definition, and registered lemmas for the definitions it uses
  * no divergence, no outcome of a kind, what it keeps of the state, reading at the counters, or
    relocation, by one walk of its body
  * `semwalk`, with `@[semwalk]` on each proved lemma; `semwalk_idx` for a computed index
*
  * an invariant of the state that the three primitives of a frame semantics keep
  * the invariant at every configuration that a run of the machine reaches, and where it halts
  * {name}`FVM.SemM.Preserves.mstep`, then {name}`FVM.SemM.Preserves.star` and
    {name}`FVM.SemM.Preserves.halts`
:::
