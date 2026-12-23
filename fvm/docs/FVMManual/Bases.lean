import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The bases" =>
%%%
tag := "bases"
%%%

A theorem about runs is stated over a monad built from transformers, and the innermost monad,
inside all the transformers, decides what a run keeps: whether it ended, with what result, and
which events it emitted, even when it never ends. That monad is the base
({ref "bases-what-a-base-is"}[What a base is]), and no one base serves every use. An executable
check wants a base that computes and keeps the result; a property of runs that never end, such as
"every event is allowed", needs a base that keeps their events. FVM gives every type class that its
layers ask of a monad to three bases: {name}`Option`, the log base and the trace base. This chapter
describes each of them, what it keeps of a run, and how a language chooses one; then on which monad
FVM states a theorem about runs, and how a language uses it on a richer monad.

- {ref "bases-what-a-base-is"}[What a base is]: the base's place in the monad, and one table of the
  type classes that the layers ask of it, with the instances of the three bases.
- {ref "bases-option"}[`Option`], {ref "bases-the-log-base"}[The log base] and
  {ref "bases-events-and-the-trace-base"}[Events and the trace base]: the three bases, from the one
  that keeps least to the one that keeps most.
- {ref "bases-divergence-postconditions"}[Divergence postconditions] and
  {ref "bases-erasure-to-the-log-base"}[Erasure to the log base]: what a triple can say about a run
  of the trace base that never ends, and how a proof over the log base carries over to it.
- {ref "bases-choosing-a-base"}[Choosing a base] and
  {ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]: which base a language
  takes, and on which monad FVM states each theorem.

The chapter is not a layer. The instances of {name}`Option` and of the log base sit with their
type classes, in Lean, `Std.WP` and the base, iteration, logic and machine layers; the trace base
and its instances are modules of the trace layer that import none of the modules the trace chapter
lists ({ref "trace-layer"}[The trace layer]). The
{ref "machine-layer"}[machine chapter] says what a base must provide, and the
{ref "trace-layer"}[trace chapter] builds on the trace base: it classifies its runs, reads them as
step sequences, and runs the machine over it.

```lean -show
namespace Bases
```

```lean
open Lean.Order Std.WP FVM

variable {α β : Type}
```

# What a base is
%%%
tag := "bases-what-a-base-is"
%%%

A base is the innermost monad of a monad built from transformers, inside all of them. In the
machine layer's monad `SemB ε σ B = ExceptT ε (StateT σ B)` it is `B`: the transformers around it
hold the outcomes `ε` and the state `σ`, and the base says how a run ends and what it records.

The base's order decides what a divergence keeps. Every loop and every call is a least fixpoint,
the supremum of its approximations
({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]); for a run that never
ends none of them has a result, and the run keeps what their supremum keeps. At {name}`Option`
and the log base, every divergence is the bottom and keeps nothing. At the trace base, a
divergence keeps the events it emitted, and only a divergence silent from the start, with no
event, is the bottom ({ref "bases-why-a-divergence-keeps-its-partial-trace"}[Why a divergence
keeps its partial trace]).

## What each layer needs
%%%
tag := "background-what-each-layer-needs"
%%%

FVM is generic in the monad: a language can use any monad with the type classes that each layer
asks for. A base must have them all, since the monads built over it get theirs from it through the
transformers.
The table gives, for each type class, the module that declares it, what it says, the lowest layer
that asks for it, and the module that gives each base its instance. The log base has no instance
of its own: it has those of {name}`Option` lifted through {name}`StateT`, which the module of
{name}`Option`'s instance also gives ({ref "bases-the-log-base"}[The log base]).

:::table +header
*
  * type class
  * from
  * what it says
  * first asked by
  * {name}`Option`
  * the log base
  * the trace base
*
  * {name}`CCPO` on `m α`, for every `α`
  * Lean
  * `m α` is ordered by definedness, and every chain has a supremum
  * {ref "base-layer"}[base layer], for {name}`FVM.iter`
  * Lean
  * Lean, the {name}`StateT` lift
  * `FVM.Core.Trace.T`
*
  * {name}`MonoBind`
  * Lean
  * bind preserves the order in both arguments
  * {ref "base-layer"}[base layer], for {name}`FVM.iter`
  * Lean
  * Lean, the {name}`StateT` lift
  * `FVM.Core.Trace.T`
*
  * {name}`LawfulMonad`
  * Lean
  * the monad laws
  * {ref "iteration-layer"}[iteration layer], for the laws between loops
  * Lean
  * Lean, the {name}`StateT` lift
  * `FVM.Core.Trace.T`
*
  * {name}`FVM.BindAdm`
  * `FVM.Core.Order`
  * "`x >>= k` is below `c`" is admissible in `x`
  * {ref "iteration-layer"}[iteration layer], for the laws that compose a loop with what follows it
  * `FVM.Core.Order`
  * `FVM.Core.Order`, the {name}`StateT` lift
  * `FVM.Core.Trace.T`
*
  * {name}`FVM.Stuck`
  * `FVM.Core.Iteration.Fuel`
  * a bottom that programs can compute with
  * {ref "iteration-layer"}[iteration layer], for the unrollings {name}`FVM.iterFuel`
  * `FVM.Core.Iteration.Fuel`
  * `FVM.Core.Iteration.Fuel`, the {name}`StateT` lift
  * `FVM.Core.Trace.Fuel`
*
  * {name}`WPMonad`
  * `Std.WP`
  * {name Std.WP.WP.wp}`wp` and triples, for `vcgen`
  * {ref "logic-layer"}[logic layer], for the program logic
  * `Std.WP`
  * `Std.WP`, the {name}`StateT` lift
  * `FVM.Core.Trace.WP`
*
  * {name}`FVM.PartialWP`
  * `FVM.Core.Logic.Admissible`
  * partial triples are admissible under the side condition `divOK`
  * {ref "logic-layer"}[logic layer], for partial correctness of loops and recursive functions
  * `FVM.Core.Logic.Admissible`
  * `FVM.Core.Logic.Admissible`, the {name}`StateT` lift
  * `FVM.Core.Trace.Partial`
*
  * {name}`FVM.ResultView`, {name}`FVM.ResultView.Logic`
  * `FVM.Core.Machine.View`
  * how a run of the base ends, and how to read {name Std.WP.WP.wp}`wp` through it
  * {ref "machine-layer-the-monad-semb-and-its-base"}[machine layer], for the theorems on the monad
    {name}`FVM.SemB`
  * `FVM.Core.Machine.View`
  * `FVM.Core.Machine.View`, the {name}`StateT` lift
  * `FVM.Core.Trace.View`
:::

The effects and choice layers ask no new type class of the monad, only {name}`FVM.HasTicks` of
the state, which exposes the counters at which a run reads its oracles, functions in a reader from
which a run reads its internal choices and the answers it receives from outside
({ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and environment
answers]). Their monad has every type class of the table but the result
views ({ref "effects-layer-the-classes-of-semm"}[The type classes of `SemM`]); the theorems that
need a view apply to it at fixed oracles
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]).

The memory layer asks no new type class of the monad either: its type classes are on a memory
model ({ref "memory-layer-the-laws"}[The laws]).

## Monads built from transformers that have every instance
%%%
tag := "background-monads-built-from-transformers-that-have-every-instance"
%%%

{name}`ExceptT`, {name}`StateT` and {name}`ReaderT` lift each type class of the table from the
inner monad, except the result views, which FVM lifts through {name}`StateT` only. So every monad
built from these three over any of the three bases has the type classes that the layers up to the
logic layer ask for, and instance search finds them, the side condition of {name}`FVM.PartialWP`
included ({ref "logic-layer-admissible-triples"}[Admissible triples]). The semantic monad of the
{ref "effects-layer"}[effects layer] is one of them. Here instance search finds three:

```lean
example {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [BindAdm m] {ρ ε σ : Type} :
    BindAdm (ReaderT ρ (ExceptT ε (StateT σ m))) :=
  inferInstance

example {ρ ε σ : Type} : Stuck (ReaderT ρ (ExceptT ε (StateT σ Option))) := inferInstance

example {σ : Type} : ResultView (StateT σ Option) := inferInstance
```

{name}`FVM.BindAdm` comes through three transformers over any base that has it, and
{name}`FVM.Stuck` likewise over {name}`Option`; a result view comes through {name}`StateT`, the one
transformer that lifts it.

# `Option`
%%%
tag := "bases-option"
%%%

{name}`Option` is the poorest base: a run ends with a result `some a`, or has none,
{name Option.none}`none`, and records nothing else. Its order is flat, with the bottom
{name Option.none}`none` ({ref "background-computations-ordered-by-definedness"}[Computations
ordered by definedness]), which is also its computable bottom {name FVM.Stuck.stuck}`stuck`
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]). So every divergence
is {name Option.none}`none` and keeps nothing, and so is an unrolling out of fuel:

```lean
example : (stuck : Option α) = none := rfl
```

Its result view has the positions {name}`Unit`: a run ends with `a` when it is `some a`
({name}`FVM.instResultViewOption`). Its assertions are `Prop`s, and the base's part of an
exception postcondition is a divergence postcondition `Unit → Prop`, which the logic reads on the
run {name Option.none}`none` ({name}`Std.WP.Option.instWPMonad`,
{ref "background-exception-postconditions"}[Exception postconditions]).
{name}`FVM.ResultView.Logic` reads an assertion as itself at the one position, and its exception
postcondition for total correctness, `fun _ => False`, rejects {name Option.none}`none`
({name}`FVM.instResultViewLogicOption`). The side condition of {name}`FVM.PartialWP` is
`divOK P D = P → D ()`: the divergence postcondition `D` holds wherever the precondition `P`
does ({ref "logic-layer-admissible-triples"}[Admissible triples]):

```lean
example : ResultView.Pos Option = Unit := rfl

example : ResultView.Logic.total Option = fun _ => False := rfl

example : PartialWP Option Prop (Unit → Prop) (fun P D => P → D ()) := inferInstance
```

The order is flat, so fuel loses no result: the loop returns `r` exactly when some unrolling does
({name}`FVM.iter_eq_some_iff`, {ref "iteration-layer-enough-fuel-gives-the-loop"}[Enough fuel
gives the loop]). An unrolling over {name}`Option` computes, in the kernel too, and its values have
{name}`DecidableEq` when its results do, so `#guard` and `decide` can check them. So
{name}`Option` suits executable checks, such as the
{ref "machine-layer-bounded-checks"}[bounded checks], and most tests.

# The log base
%%%
tag := "bases-the-log-base"
%%%

The _log base_ {name}`FVM.LogBase` `Ev` is `StateT (List Ev) Option`: {name}`Option` with a _log_,
a list of events of a type `Ev` ({ref "bases-events-histories-and-streams"}[Events, histories and
streams]), in its state. A program records an event by appending it to the log. A run that halts
keeps the events it recorded in its final log; a run that never ends is {name Option.none}`none`
from every log, and loses them.

Its positions are the log so far, beside the position {name}`Unit` of {name}`Option`. A run of
{name}`FVM.SemB` over the log base that sets the state to `s'` and records an event `e` ends with
the state `s'`, at the position whose log ends with `e`:

```lean
example {Ev : Type} : ResultView.Pos (LogBase Ev) = (List Ev × Unit) := rfl

example {ε σ Ev : Type} (s s' : σ) (e : Ev) (l : List Ev) :
    view ((set s' *> monadLift (modify (· ++ [e]) : LogBase Ev Unit) :
      SemB ε σ (LogBase Ev) Unit).run s) (l, ()) =
      some ((.ok (), s'), (l ++ [e], ())) :=
  rfl
```

Its assertions read the log, its divergence postcondition is that of {name}`Option`, and the side
condition `divOK` asks that postcondition wherever the precondition holds, at every log:

```lean
example {Ev : Type} :
    PartialWP (LogBase Ev) (List Ev → Prop) (Unit → Prop) (fun P D => ∀ l, P l → D ()) :=
  inferInstance
```

FVM states no instance for the log base itself, by design. {name}`FVM.LogBase` is reducible, so
instance search finds the instances of {name}`Option` lifted through {name}`StateT`. A direct
instance would give the same monad a second instance of the type class, which need not agree with
the lift.

The log is part of the state, which a run can read and overwrite, so a run's final log need not
extend the log it started from. So the log base has no counterpart of the trace base's "the events
before the step that overflows are a prefix of the unbounded run's"
({ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness],
*Limits*).

The log base is the target of the erasure {name}`FVM.T.erase`, which maps a run of the trace base
to a run of the log base and forgets the stream of a run that never ends
({ref "bases-erasure-to-the-log-base"}[Erasure to the log base]).

# Events and the trace base
%%%
tag := "bases-events-and-the-trace-base"
%%%

The trace base keeps the events of a run in the run's value, where the log base keeps them in its
state. This part defines events and traces, then the trace base, whose runs keep their events
even when they never end.

## Events, histories and streams
%%%
tag := "bases-events-histories-and-streams"
%%%

An _event_ is a value of a type `E` that a run _emits_: what the run shows outside. In this
chapter `E` is always the event type, never the exception postcondition of a triple as in
{ref "background-exception-postconditions"}[Exception postconditions]. A step that emits no event
is _silent_. The _trace_ of a run is its events in order, and the _history_ is the events emitted
before a run starts. The _final history_ of a halted run is its history followed by its trace.

A run that never ends may emit infinitely many events, so its trace is a _partial stream_ `Str E`
({name}`FVM.Str`), a function from indices to `Option E`: the event at index `n` is known,
`some e`, or not produced yet, {name Option.none}`none`. Streams are ordered index by index by the
flat order of {name}`Option` ({ref "background-computations-ordered-by-definedness"}[Computations
ordered by definedness]). So a stream grows by filling indices, and never changes a known one. A
stream has a _gap_ when an index is unknown while a later one is known. The empty stream
`Str.empty` ({name}`FVM.Str.empty`) knows no index.

`Str.prepend l s` ({name}`FVM.Str.prepend`) is the list `l`, then the stream `s`, and
`Str.ofList l` ({name}`FVM.Str.ofList`) is `l`, then nothing. A finite list is a _prefix of a
trace_ that starts with it. A finite trace is below every stream that starts with it:

```lean
variable {E : Type}

example (l : List E) (s : Str E) : Str.ofList l ⊑ Str.prepend l s :=
  Str.ofList_le_prepend l s
```

## The trace base `T`
%%%
tag := "bases-the-trace-base-t"
%%%

A run of the trace base `T E α` ({name}`FVM.T`) is one of two kinds:

- `T.ret l a` ({name FVM.T.ret}`ret`): it _halted_, with the finite trace `l` and the value `a`;
- `T.div s` ({name FVM.T.div}`div`): it has no value, yet (in an approximation of a loop) or ever
  (in a run that never ends), and has emitted the stream `s` so far.

Bind runs the continuation on the value of a halted run, and puts that run's trace in front of the
continuation's, with `T.prepend` ({name}`FVM.T.prepend`). A run with no value has nothing to
continue. The base's one command is `T.emit e` ({name}`FVM.T.emit`), which emits `e` and halts.

```lean
example (l : List E) (a : α) (f : α → T E β) : (T.ret l a >>= f) = T.prepend l (f a) :=
  T.ret_bind l a f
```

The trace base has no failure. A run with no value comes from a fixpoint, where it is a
divergence, or from {name FVM.Stuck.stuck}`stuck`, which an unrolling continues with where its fuel
runs out ({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]). The ways a
run stops without a result are outcomes, thrown by an {name}`ExceptT` around it
({ref "background-why-divergence-is-the-bottom"}[Why divergence is not an outcome]).

The order is _trace extension_: a run is below another when the second knows more of the same
trace. A `div s` is below a `div s'` when `s ⊑ s'`, and below a halted run `ret l a` when
`s ⊑ Str.ofList l`, that is, when every event that `s` knows is the event of `l` at that index. A
halted run is below only itself. So the bottom is `div Str.empty`, a run with no value and no
event. Here `y.events` ({name}`FVM.T.events`) is the trace of `y` as a stream:

```lean
example : (⊥ : T E α) = .div Str.empty :=
  T.bot_eq

example (s : Str E) (y : T E α) : (T.div s : T E α) ⊑ y ↔ s ⊑ y.events :=
  T.div_le_iff
```

## Why a divergence keeps its partial trace
%%%
tag := "bases-why-a-divergence-keeps-its-partial-trace"
%%%

In the log base ({ref "bases-the-log-base"}[The log base]), a run that never ends gives
{name Option.none}`none` and loses its events. Every unrolling of a loop that never leaves is
{name Option.none}`none`, so its least fixpoint is {name Option.none}`none` too.

In the trace base, the supremum of a chain is one of its elements, or no element has a value and the
supremum is the {name FVM.T.div}`div` of the index-by-index supremum of their streams
({name}`FVM.T.csup_cases`). A loop is the supremum of its approximations
({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]), and for a loop that
never leaves none of them has a value. So such a loop is the {name FVM.T.div}`div` of every event it
emits, finitely or infinitely many. Only a run that is silent from the start is the bottom. A stream
is a function from indices, so the least fixpoint builds this trace as it builds any value: the
trace base needs no _coinductive_ definition, one that gives an infinite object by how it unfolds,
step after step.

The same fact makes admissibility easy to prove. A property that holds of every run with no value
is admissible, since the supremum of a chain is one of its elements or a run with no value.
{name}`FVM.BindAdm`, {name}`FVM.PartialWP` and {name}`FVM.ResultView`, in the next section, rest on
this fact:

```lean
example (Q : T E α → Prop) (h : ∀ s, Q (.div s)) : admissible Q :=
  T.adm_of_div Q h
```

*Design.* Two simpler bases fail. A list of events beside an {name}`Option` result, ordered by list
extension and appended to by bind, has no supremum for the chain of a run that emits forever. A
stream beside an {name}`Option` result keeps the events, but bind must put the next run's events
at the first unknown index. So on a halted run whose stream has a gap, `x >>= pure` loses the
events after the gap, and the monad is not lawful. The sum
of the two kinds of run has suprema and a lawful bind: a halted run's trace is a list, which bind
appends to, and a run with no value has nothing to continue.

## The type classes of `T`
%%%
tag := "bases-the-classes-of-t"
%%%

`T E` has every type class of {ref "background-what-each-layer-needs"}[What each layer needs]:

- {name}`LawfulMonad`, {name}`CCPO` and {name}`MonoBind`: the monad laws, and trace extension,
  which bind keeps, since putting a trace in front of two runs keeps their order.
- {name}`FVM.BindAdm`: the supremum of a chain is one of its elements, or no element has a value,
  and then bind does nothing. {ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a
  monad] says why the type class is needed.
- {name}`FVM.Stuck`: {name FVM.Stuck.stuck}`stuck` is `div Str.empty`, so an unrolling out of fuel
  is the {name FVM.T.div}`div` of the events it emitted so far.
- {name}`WPMonad` and {name}`FVM.PartialWP`: the next part.
- {name}`FVM.ResultView`: the positions are histories. A halted run `ret l a`, seen after the
  history `h`, ends with `a` at the history `h ++ l`; a run with no value has no result.
  {name}`FVM.ResultView.Logic` reads an assertion at the history.

So every theorem that the layers up to the machine layer state for a monad with these type
classes applies to the trace base; those of the machine layer apply through {name}`FVM.SemT`,
which is {name}`FVM.SemB` over it. As over the other bases, instance search finds the type classes
over every monad built from {name}`ReaderT`, {name}`ExceptT` and {name}`StateT` over it
({ref "background-monads-built-from-transformers-that-have-every-instance"}[Monads built from
transformers that have every instance]):

```lean
example : BindAdm (T E) := inferInstance

example {ε σ : Type} : Stuck (ExceptT ε (StateT σ (T E))) := inferInstance

example {σ : Type} : ResultView (StateT σ (T E)) := inferInstance

example : ResultView.Pos (T E) = List E := rfl
```

From the empty history, a view reads a halted run back ({name}`FVM.T.view_nil_eq_some`). So a
theorem of the machine layer, stated through the view, gives the run of the trace base itself:

```lean
example {x : T E α} {a : α} {l : List E} : view x [] = some (a, l) ↔ x = .ret l a :=
  T.view_nil_eq_some
```

# Divergence postconditions
%%%
tag := "bases-divergence-postconditions"
%%%

On the trace base, what a triple says about a run that never ends is a property of its whole
trace.

## Weakest preconditions on the trace base
%%%
tag := "bases-weakest-preconditions-on-the-trace-base"
%%%

The assertions of the trace base are `List E → Prop`: they read the history. The base's part of an
exception postcondition ({ref "background-exception-postconditions"}[Exception postconditions]) is
a _divergence postcondition_ `D : DivPost E` ({name}`FVM.DivPost`), a property of a stream. It is
read on the history followed by everything the run emitted, possibly infinitely many events. A
halted run `ret l a` applies the postcondition to `a` and to the history extended by `l`; a run
`div s` applies `D` to the history followed by `s`:

```lean
example (l : List E) (a : α) (post : α → List E → Prop) (D : DivPost E) (h : List E) :
    wp (T.ret l a) post D h = post a (h ++ l) :=
  T.wp_ret l a post D h

example (s : Str E) (post : α → List E → Prop) (D : DivPost E) (h : List E) :
    wp (T.div s : T E α) post D h = D (Str.prepend h s) :=
  T.wp_div s post D h
```

For {name Std.WP.WP.wp}`wp`, the history only grows: `T.emit e` appends `e` to it, and its triple
is registered for `vcgen` ({name}`FVM.T.emit_spec`):

```lean
example (e : E) (post : Unit → List E → Prop) (D : DivPost E) :
    Triple (T.emit e) (fun h => post () (h ++ [e])) post D :=
  T.emit_spec e post D
```

*Design.* A divergence postcondition reads the history and the run's own events together, as one
stream. Read apart, as `D h s`, the bind law of {name}`WPMonad`, which reads the weakest
precondition of `x >>= f` through `x` and then `f`, fails. After a first run that
halted with the trace `l`, the continuation's divergence would be judged as `D (h ++ l) s`, while
the bind law needs it to be judged as the whole run's, `D h (Str.prepend l s)`, and the two
differ. For instance, from the empty history, a `D` that asks for a nonempty history accepts the
continuation's divergence after a nonempty `l`, and rejects the whole run's.

## Four divergence postconditions
%%%
tag := "bases-four-divergence-postconditions"
%%%

A run that never ends emits finitely many events or infinitely many. In the first case it is a
_silent divergence_: from some point on, it runs forever and emits nothing. In the second it is
an _eventful divergence_. Four divergence postconditions serve proofs:

:::table +header
*
  * divergence postcondition
  * what it asks of a run that never ends
  * admissible
*
  * {name FVM.DivPost.«partial»}`FVM.DivPost.partial`
  * nothing
  * yes
*
  * {name}`FVM.DivPost.total`
  * that there is none
  * no
*
  * {name}`FVM.DivPost.eventful`
  * that every index of its trace is known; for a run
    {ref "trace-layer-traces-without-gaps"}[without gaps], that means infinitely many events
  * no
*
  * {name}`FVM.DivPost.always` `G`
  * that every event meets `G` at its index
  * after a history that meets `G`
:::

The last column says whether the weakest precondition with that divergence postcondition,
`fun x => wp x post D h`, is admissible in the run `x`. Here `G : Nat → E → Prop` is an _event
predicate_: a property of an event and of its index,
counted from the first event of the history. {name FVM.DivPost.«partial»}`FVM.DivPost.partial` and
{name}`FVM.DivPost.total` are the two choices of
{ref "background-partial-and-total-correctness"}[Partial and total correctness]. A finite history
does not change whether every index of a trace is known, so {name}`FVM.DivPost.eventful` judges a
run the same after every history:

```lean
example (h : List E) (s : Str E) :
    DivPost.eventful (Str.prepend h s) ↔ DivPost.eventful s :=
  DivPost.eventful_prepend h s
```

`DivPost.always G` says nothing about a run that halts. To ask `G` of every event of every run, the
postcondition `T.safePost G post` ({name}`FVM.T.safePost`) also asks it of the final history. With
the two, a run meets the triple when the history followed by its trace meets `G` everywhere, and
`post` holds if the run halts:

```lean
example (x : T E α) (G : Nat → E → Prop) (post : α → List E → Prop) (h : List E) :
    wp x (T.safePost G post) (DivPost.always G) h ↔
      DivPost.always G (Str.prepend h x.events) ∧ ∀ l a, x = .ret l a → post a (h ++ l) :=
  T.wp_safe_iff x G post h
```

## Admissibility decides the proof method
%%%
tag := "bases-admissibility-decides-the-proof-method"
%%%

Fixpoint induction proves only admissible properties, which hold of the bottom
({ref "background-why-fixpoint-induction-needs-admissibility"}[Why fixpoint induction needs
admissibility]). The bottom of the trace base is `div Str.empty`, which emits nothing. It has no
value, which {name}`FVM.DivPost.total` rejects, and after any history its trace is finite, which
{name}`FVM.DivPost.eventful` rejects. Neither is admissible, and both need a measure: the total
rules of {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`], or the rule of
{ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps].

```lean
example (post : α → List E → Prop) (h : List E) :
    ¬ admissible (fun x : T E α => wp x post DivPost.eventful h) :=
  T.not_adm_wp_eventful post h
```

{name FVM.DivPost.«partial»}`FVM.DivPost.partial` is admissible. `DivPost.always G` is admissible
after a history that meets `G`, one whose every event meets `G` at its index ({name}`FVM.SafeHist`):
an event of the supremum of a chain is an
event of one of its elements, so if every element meets `G`, the supremum does.

```lean
example (post : α → List E → Prop) (G : Nat → E → Prop) (h : List E) (hh : SafeHist G h) :
    admissible (fun x : T E α => wp x post (DivPost.always G) h) :=
  T.adm_wp_always post G h hh
```

After a history that breaks `G`, not even the bottom meets `DivPost.always G`, which is why the
side condition `divOK` of the trace base's instance {name}`FVM.T.instPartialWP` reads the
precondition ({ref "logic-layer-admissible-triples"}[Admissible triples]). Partial correctness
meets that side condition whatever the precondition; `DivPost.always G` meets it when the
precondition allows only histories that meet `G`.

Admissibility matters only where a loop or a recursive function is proved. The weakest
precondition of a bind is built from those of its parts whatever the divergence postcondition, so
the rest of a program is proved the same way for all four. For
{name FVM.DivPost.«partial»}`FVM.DivPost.partial`, and for `DivPost.always G` under a
precondition that allows only histories that meet `G`, a loop invariant suffices: the partial
rule {name}`FVM.iter_partial` asks for `divOK`, which they meet
({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]). For {name}`FVM.DivPost.total`
and {name}`FVM.DivPost.eventful`, `divOK` fails, so no invariant alone proves a loop's triple. A
measure must decrease on every step that continues ({name}`FVM.iter_total`, which proves that the
loop halts), or on every silent step
({ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps]). The
second is proved one step at a time, from one triple per step
({name}`FVM.TStep.wp_eventful_of_measure_vc`), not through the loop's fixpoint.

# Erasure to the log base
%%%
tag := "bases-erasure-to-the-log-base"
%%%

The _erasure_ `T.erase` ({name}`FVM.T.erase`) maps the trace base to the log base
{name}`FVM.LogBase` `E`. It forgets the stream of a run that never ends, which becomes
{name Option.none}`none`, and appends the trace of a halted run to the log. It is an iteration
morphism ({name}`FVM.T.erase_iterMorph`, {ref "base-layer-changing-the-monad-under-a-loop"}[Changing
the monad under a loop]), so it commutes with loops:

```lean
example {S R : Type} (step : S → T E (S ⊕ R)) (s : S) :
    T.erase (iter step s) = iter (fun s => T.erase (step s)) s :=
  T.erase_iter step s
```

Iteration morphisms lift through {name}`ReaderT`, {name}`ExceptT` and {name}`StateT`, so a monad
built from them over the trace base has an erasure that commutes with loops too, such as the
effects layer's ({ref "effects-layer-the-monad-logm-and-the-erasure"}[The monad `LogM` and the
erasure]).

A triple about the erasure `T.erase x` over the log base is a triple about `x` over the trace base
whose divergence postcondition ignores the trace ({name}`FVM.T.wp_erase`), so a proof done over the
log base serves for a computation of the trace base. The trace layer states it on `T` itself, and
the effects layer on its monad ({ref "effects-layer-triples-through-the-erasure"}[Triples through
the erasure]):

```lean
example (x : T E α) (post : α → List E → Prop) (D : Unit → Prop) (h : List E) :
    wp (T.erase x) post D h = wp x post (fun _ => D ()) h :=
  T.wp_erase x post D h
```

*Limits.* Only triples whose divergence postcondition ignores the trace carry over. One that reads
the stream, such as {name}`FVM.DivPost.eventful`, has no counterpart over the log base, which keeps
no stream.

```lean -show
end Bases
```

# Choosing a base
%%%
tag := "bases-choosing-a-base"
%%%

Each base keeps more of a run than the one before it in the table, and states more:

:::table +header
*
  * base
  * what it keeps of a run
  * enough for
*
  * {name}`Option`
  * whether the run ended, and with what; a divergence and an unrolling out of fuel keep nothing
  * executable checks; contracts on results and outcomes, for partial or total correctness
*
  * the log base
  * also the events of a run that halts, in a log that the run can read and overwrite
  * contracts on the events of runs that halt; executable checks that read the log
*
  * the trace base
  * also the events of a run that never ends, as a stream; a run only extends its trace
  * the events of runs that never end: eventful or silent divergence, an event predicate on every
    event of a run that never halts; the events before the step that overflows as a prefix of
    the unbounded run's
:::

A triple about a run of the trace base whose divergence postcondition ignores the trace can also
be proved on the log base: {name}`FVM.T.wp_erase` carries a triple about `T.erase x` over the log
base to the triple about `x` ({ref "bases-erasure-to-the-log-base"}[Erasure to the log base]). The
proof is no easier there, but it gains reuse and a guarantee by type: a proof about a program
written over the log base serves for a program of the trace base once `simp` shows that the first
is the erasure of the second, and over the log base a divergence postcondition is a property of
{name}`Unit`, so a proof cannot read the stream of a run that never ends. FVM states this transfer
on `T` itself and on the effects layer's monad
({ref "effects-layer-triples-through-the-erasure"}[Triples through the erasure]), not on the other
monads built over `T`.

# One theorem on four monads
%%%
tag := "bases-one-theorem-on-four-monads"
%%%

A theorem about runs can be stated on four monads, each built on the one before or on a base:
{name}`FVM.SemB`, the machine layer's monad of a state and outcomes over a base
({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]);
{name}`FVM.SemT`, which is {name FVM.SemB}`SemB` over the trace base; {name}`FVM.LogM`, the
semantic monad over the log base; and the semantic monad {name}`FVM.SemM`, which is
{name FVM.SemT}`SemT` with the effects layer's two oracles in a reader around it
({ref "effects-layer"}[The effects layer]). FVM states each theorem once, on the _lowest monad_
where it holds:

- on {name FVM.SemB}`SemB` over every base with a result view, when the theorem says only whether
  and how a run ended, as the bounded checks and time travel do;
- on {name FVM.SemT}`SemT`, when it reads the events of a run that never ends, as adequacy does;
- on {name FVM.SemM}`SemM`, when it needs the oracles themselves, as the any-behaviour reading does,
  which fixes the environment oracle and ranges over the internal one
  ({ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every environment oracle]).

Its forms on the richer monads are not shipped. Each would be a copy of the theorem, with its tests
and its explanation, and every change to the theorem would have to be made again on each copy. A
form at every oracle follows from the lower theorem in two or three lines, which a language writes
where it needs them.

```lean -show
namespace BasesLift
```

```lean -show
open Lean.Order Std.WP FVM

variable {ε σ E : Type}
```

*The lift.* At fixed oracles `o`, a program `x` of {name FVM.SemM}`SemM` is the program
`ReaderT.run x o` of {name FVM.SemT}`SemT`, with the same run ({name}`FVM.SemM.run_eq_semB`). A
theorem of a lower monad holds on {name FVM.SemM}`SemM`, at every oracle, in three steps:

1. Fix the oracles. The run of `x` at `o` is that of `ReaderT.run x o`. A loop at `o` is the loop
   of its step at `o` ({name}`ReaderT.run_iter`, {name}`ReaderT.run_iterFuel`). The
   machine and the big step of a frame semantics `F` at `o` are those of `F.at o`
   ({name}`FVM.runM_run_reader`, {name}`FVM.callBig_run_reader`), and so is its event step
   ({name}`FVM.SemM.machineStep_at`). Primitives that never diverge at every oracle never diverge
   at `o` ({name}`FVM.FrameSem.PrimsNoDivAll.at`). A triple holds when it holds at every `o`
   ({name}`ReaderT.triple_run_iff`).
2. If the lower theorem reads a run through a result view, read the run from the empty history.
   There the view of the trace base gives back the value and the events of a halted run, and
   nothing for a run that never ends ({name}`FVM.T.view_nil_eq_some`,
   {ref "bases-the-classes-of-t"}[The type classes of `T`]).
3. Apply the lower theorem at an arbitrary `o`.

Here is the lift of a bounded check: a run of an unrolling that ends is the loop's run
({name}`FVM.SemB.run_iter_of_iterFuel`, {ref "machine-layer-bounded-checks"}[Bounded checks]). In
each `rw`, the first two rewrites fix the oracles, and the third reads the run from the empty
history; the machine layer's theorem then applies at `o`:

```lean
example {S R : Type} {step : S → SemM ε σ E (S ⊕ R)} {k : Nat} {s : S} {o : Orc} {st : σ}
    {l : List E} {p : Except ε R × σ} (h : (iterFuel step k s).run o st = .ret l p) :
    (iter step s).run o st = .ret l p := by
  rw [SemM.run_eq_semB, _root_.ReaderT.run_iterFuel, ← T.view_nil_eq_some] at h
  rw [SemM.run_eq_semB, _root_.ReaderT.run_iter, ← T.view_nil_eq_some]
  exact SemB.run_iter_of_iterFuel h
```

The monad {name FVM.LogM}`LogM` is {name FVM.SemB}`SemB` over the log base inside the same reader,
so the first step alone carries a theorem of {name FVM.SemB}`SemB` to it. A theorem that needs a
tactic on {name FVM.SemM}`SemM` itself is stated there: `vcgen` needs a triple of each command of
{name FVM.SemM}`SemM`, so the triple of the command that an unrolling runs when its fuel runs out
is shipped ({name}`FVM.SemM.stuck_spec`).

Where each family of theorems is stated, and its form on each monad, one row per family:

:::table +header
*
  * family
  * {name FVM.SemB}`SemB`
  * {name FVM.SemT}`SemT`
  * {name FVM.LogM}`LogM`
  * {name FVM.SemM}`SemM`
*
  * bounded checks ({ref "machine-layer-bounded-checks"}[Bounded checks])
  * stated: {name}`FVM.SemB.bounded_bug_real`, {name}`FVM.SemB.bounded_sound`,
    {name}`FVM.SemB.iter_of_iterFuel_total`
  * the {name FVM.SemB}`SemB` form at the trace base; for `vcgen`, {name}`FVM.SemT.stuck_spec`
  * the {name FVM.SemB}`SemB` form at the log base, at fixed oracles
  * the lift; for `vcgen`, {name}`FVM.SemM.stuck_spec`
*
  * adequacy and the three kinds of run
    ({ref "trace-layer-adequacy-of-the-machine"}[Adequacy of the machine])
  * none: the theorems read the events of a run that never ends
  * stated: {name}`FVM.SemT.callBig_run_eq`, {name}`FVM.SemT.callBig_classify`,
    {name}`FVM.SemT.callBig_not_reachesSilentDiv_iff_wp`
  * none: the log base keeps no events of a run that never ends
  * the lift, with {name}`FVM.SemM.machineStep_at` and {name}`FVM.FrameSem.PrimsNoDivAll.at`
*
  * time travel ({ref "machine-layer-time-travel"}[Time travel])
  * stated: {name}`FVM.SemB.behAny_iff_exc`, {name}`FVM.SemB.behAny_iff_wp`,
    {name}`FVM.SemB.forall_noUB_iff_wp`
  * the {name FVM.SemB}`SemB` forms at the trace base
  * the {name FVM.SemB}`SemB` forms at the log base, at fixed oracles
  * the lift at both oracles, with {name}`FVM.SemM.reachesUB_iff`; stated: the any-behaviour
    reading at every environment oracle, {name}`FVM.SemM.behAny_iff_exc`,
    {name}`FVM.SemM.behAny_iff_wp`
:::

```lean -show
end BasesLift
```

The test modules `FVM.Tests.Core.Effects.Bounded`, `FVM.Tests.Core.Effects.Adequacy` and
`FVM.Tests.Core.Effects.TimeTravel` run the lift once per family.

# Reference
%%%
tag := "bases-reference"
%%%

Modules `FVM.Core.Trace.T`, `FVM.Core.Trace.Hist`, `FVM.Core.Trace.WP`, `FVM.Core.Trace.Fuel`,
`FVM.Core.Trace.Partial`, `FVM.Core.Trace.Erase` and `FVM.Core.Trace.View`, the trace base and its
instances, one section each. They import no module of the trace layer's chapter; the maps of a run's
events, `FVM.Core.Trace.Map`, are in {ref "trace-layer-reference"}[the trace layer's reference],
since their filter reads traces without gaps ({name}`FVM.Str.GapFree`, from
`FVM.Core.Trace.Classify`). Every section lists its main declarations, then shows the docstrings of
the most important ones. The instances of {name}`Option` and of the log base are in the modules of
their type classes, {ref "base-layer-fvmorder"}[`FVM.Core.Order`],
{ref "iteration-layer-fvmiterationfuel"}[`FVM.Core.Iteration.Fuel`],
{ref "logic-layer-fvmlogicadmissible"}[`FVM.Core.Logic.Admissible`] and
{ref "machine-layer-fvmmachineview"}[`FVM.Core.Machine.View`], which also declares
{name}`FVM.LogBase`.

## `FVM.Core.Trace.T`
%%%
tag := "bases-fvmtracet"
%%%

Partial streams and the trace base, with its order and the instances of the order type classes
({ref "bases-the-trace-base-t"}[The trace base `T`]).

- {name}`FVM.Str`, with {name}`FVM.Str.empty`, {name}`FVM.Str.prepend`, {name}`FVM.Str.ofList`,
  {name}`FVM.Str.le_iff` and {name}`FVM.Str.csup_eq_some`.
- {name}`FVM.T` `E α`, with the constructors {name FVM.T.ret}`ret` and {name FVM.T.div}`div`;
  {name}`FVM.T.prepend`, {name}`FVM.T.emit`, {name}`FVM.T.events` and {name}`FVM.T.toOption`,
  which computes a halted run.
- The order {name}`FVM.T.Le`: {name}`FVM.T.eq_of_ret_le`, {name}`FVM.T.div_le_iff`,
  {name}`FVM.T.bot_le`, {name}`FVM.T.bot_eq`; suprema {name}`FVM.T.tsup` and
  {name}`FVM.T.csup_cases`; admissibility {name}`FVM.T.adm_of_div` and
  {name}`FVM.T.adm_of_adm_div`.
- The trace of a run along the order: {name}`FVM.T.events_mono`, {name}`FVM.T.chain_events` and
  {name}`FVM.T.events_csup`, by which the trace of a chain's supremum is the supremum of the
  traces.
- Instances: {name}`Monad`, {name}`LawfulMonad`, {name Lean.Order.PartialOrder}`PartialOrder`,
  {name Lean.Order.CCPO}`CCPO`, {name Lean.Order.MonoBind}`MonoBind`,
  {name Lean.Order.MonadTail}`MonadTail` and {name}`FVM.BindAdm` ({name}`FVM.T.bind_adm`);
  {name}`FVM.T.monotone_prepend`, registered for `partial_fixpoint`.

Tests: `FVM.Tests.Core.Trace.T` computes halted runs, and shows that the least fixpoint of a loop
that emits forever keeps its infinite trace, and that of a silent loop is the bottom. It also reads
the trace of a chain's supremum as the supremum of the traces.

{docstring FVM.Str}

{docstring FVM.T}

{docstring FVM.T.prepend}

{docstring FVM.T.emit}

{docstring FVM.T.toOption}

{docstring FVM.T.Le}

{docstring FVM.T.csup_cases}

{docstring FVM.T.events_csup}

{docstring FVM.T.adm_of_div}

{docstring FVM.T.bind_adm}

## `FVM.Core.Trace.Hist`
%%%
tag := "bases-fvmtracehist"
%%%

Two predicates that read no run and no monad, which the trace base and the higher layers share
without the event steps: histories that meet an event predicate, which the divergence
postconditions ask of a run that halted ({ref "bases-divergence-postconditions"}[Divergence
postconditions]), and the two properties of the indices of an infinite sequence.

- {name}`FVM.SafeHist`, with {name}`FVM.SafeHist.nil`, {name}`FVM.SafeHist.append_singleton` and
  {name}`FVM.SafeHist.cons`.
- {name}`FVM.InfOften` and {name}`FVM.EvAlways`, infinitely often and eventually always: the two
  properties of the indices of an infinite sequence, such as the steps of a run that never ends,
  with which conditions on infinite runs are stated, such as the fairness of the pool
  ({ref "pool-layer-fairness"}[Fairness]); {name}`FVM.InfOften.mono`, {name}`FVM.EvAlways.mono`,
  {name}`FVM.EvAlways.infOften` and {name}`FVM.not_infOften`, by which not infinitely often is
  eventually never.

Tests: `FVM.Tests.Core.Trace.Hist` checks histories event by event, and infinitely often and
eventually always on predicates of indices.

{docstring FVM.SafeHist}

{docstring FVM.InfOften}

{docstring FVM.EvAlways}

{docstring FVM.not_infOften}

## `FVM.Core.Trace.WP`
%%%
tag := "bases-fvmtracewp"
%%%

Weakest preconditions on the trace base, and the divergence postconditions
({ref "bases-divergence-postconditions"}[Divergence postconditions]).

- {name}`FVM.DivPost` `E`, with {name FVM.DivPost.«partial»}`FVM.DivPost.partial`,
  {name}`FVM.DivPost.total`, {name}`FVM.DivPost.eventful` and {name}`FVM.DivPost.always`;
  {name}`FVM.DivPost.eventful_prepend`, {name}`FVM.DivPost.not_eventful_ofList`;
  {name}`FVM.SafeHist.iff_always`.
- {name}`FVM.T.instWPMonad`, with {name}`FVM.T.wp_ret`, {name}`FVM.T.wp_div`,
  {name}`FVM.T.wp_eq` and {name}`FVM.T.wp_prepend`; {name}`FVM.T.emit_spec` and
  {name}`FVM.T.ret_spec`, registered for `vcgen`.
- An event predicate on every run: {name}`FVM.T.safePost` and {name}`FVM.T.wp_safe_iff`.
- Admissibility: {name}`FVM.T.adm_wp`, {name}`FVM.T.adm_wp_partial`,
  {name}`FVM.T.adm_always_prepend`, {name}`FVM.T.adm_wp_always`; and not:
  {name}`FVM.T.not_wp_bot_total`, {name}`FVM.T.not_adm_wp_total`, {name}`FVM.T.not_adm_wp_eventful`.

Tests: `FVM.Tests.Core.Trace.WP` runs `vcgen` on the trace base, and checks the admissibility of
each divergence postcondition.

{docstring FVM.DivPost}

{docstring FVM.DivPost.eventful}

{docstring FVM.DivPost.always}

{docstring FVM.T.emit_spec}

{docstring FVM.T.safePost}

{docstring FVM.T.wp_safe_iff}

{docstring FVM.T.adm_wp}

{docstring FVM.T.not_adm_wp_eventful}

## `FVM.Core.Trace.Fuel`
%%%
tag := "bases-fvmtracefuel"
%%%

The {name}`FVM.Stuck` instance of the trace base
({ref "bases-the-classes-of-t"}[The type classes of `T`]). With the instances of
{ref "iteration-layer-fvmiterationfuel"}[`FVM.Core.Iteration.Fuel`], {name}`FVM.iterFuel` runs on
every monad built from {name}`ReaderT`, {name}`ExceptT` and {name}`StateT` over the trace base.

Tests: `FVM.Tests.Core.Trace.Fuel` runs unrollings on the trace base and on {name}`FVM.SemT`: out of
fuel, the run keeps the events emitted so far, and with enough fuel it is the loop's run.

{docstring FVM.T.instStuck}

## `FVM.Core.Trace.Partial`
%%%
tag := "bases-fvmtracepartial"
%%%

The {name}`FVM.PartialWP` instance of the trace base
({ref "bases-admissibility-decides-the-proof-method"}[Admissibility decides the proof
method]).

- {name}`FVM.T.instPartialWP`.
- {name}`FVM.divOK_partial` and {name}`FVM.divOK_always` discharge its side condition for partial
  correctness, and for an event predicate from every history that meets it.

Tests: `FVM.Tests.Core.Trace.Partial` proves a loop that has no known measure by the partial Floyd
rule, with {name}`FVM.divOK_partial`, and an event predicate on every event of a loop and of a run
that never ends, with {name}`FVM.divOK_always`.

{docstring FVM.T.instPartialWP}

{docstring FVM.divOK_always}

## `FVM.Core.Trace.Erase`
%%%
tag := "bases-fvmtraceerase"
%%%

The erasure of the trace base to the log base {name}`FVM.LogBase`
({ref "bases-erasure-to-the-log-base"}[Erasure to the log base]).

- {name}`FVM.T.erase`, with {name}`FVM.T.erase_ret`, {name}`FVM.T.erase_div`,
  {name}`FVM.T.erase_prepend`, {name}`FVM.T.erase_pure`, {name}`FVM.T.erase_emit`,
  {name}`FVM.T.erase_bind` and {name}`FVM.T.erase_mono`.
- {name}`FVM.T.erase_iterMorph` and {name}`FVM.T.erase_iter`; {name}`FVM.T.erase_eq_none_iff`;
  {name}`FVM.T.wp_erase`.

Tests: `FVM.Tests.Core.Trace.Erase` erases concrete runs, and applies the commutation with loops and
the transfer of triples.

{docstring FVM.T.erase}

{docstring FVM.T.erase_iterMorph}

{docstring FVM.T.erase_iter}

{docstring FVM.T.wp_erase}

## `FVM.Core.Trace.View`
%%%
tag := "bases-fvmtraceview"
%%%

The result view of the trace base, and the logic read through it
({ref "bases-the-classes-of-t"}[The type classes of `T`]).

- {name}`FVM.T.viewAt` and {name}`FVM.T.instResultView`.
- Reading a view back as a run: {name}`FVM.T.view_nil_eq_some`, {name}`FVM.T.view_eq_some` and
  {name}`FVM.T.view_eq_none`.
- {name}`FVM.T.instResultViewLogic`.

Tests: `FVM.Tests.Core.Trace.View` runs the view, proves fuel adequacy at the trace base, and
instantiates the laws, the three ways of reading a view back as a run, and the instance of
{name}`FVM.ResultView.Logic`.

{docstring FVM.T.instResultView}

{docstring FVM.T.view_nil_eq_some}

{docstring FVM.T.view_eq_some}

{docstring FVM.T.instResultViewLogic}

## Using the bases
%%%
tag := "bases-using-the-bases"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a monad built from {name}`ReaderT`, {name}`ExceptT` and {name}`StateT` over {name}`Option`,
    the log base or the trace base
  * the type classes that the layers up to the logic layer ask for, and the result views through
    {name}`StateT`
  * instance search, from the instances of
    {ref "background-what-each-layer-needs"}[What each layer needs]; for the trace base,
    {ref "bases-the-classes-of-t"}[The type classes of `T`]
*
  * an event predicate `G`
  * `G` of every event of every run that starts from a history meeting `G`, by fixpoint induction
  * {name}`FVM.DivPost.always`, {name}`FVM.T.safePost`, {name}`FVM.divOK_always`
*
  * a triple about `T.erase x` over the log base {name}`FVM.LogBase`
  * the triple about `x` over the trace base, whose divergence postcondition ignores the trace
  * {name}`FVM.T.wp_erase`; on the effects layer's monad,
    {ref "effects-layer-triples-through-the-erasure"}[Triples through the erasure]
*
  * a theorem about runs on {name FVM.SemB}`SemB` or {name FVM.SemT}`SemT`
  * the theorem on the effects layer's monad, at every oracle
  * the lift of {ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]
:::
