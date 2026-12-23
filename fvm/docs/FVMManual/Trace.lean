import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The trace layer" =>
%%%
tag := "trace-layer"
%%%

A run that never ends is often what a program should do: a server answers requests forever. What
a proof must rule out is a run that never ends and shows nothing more, a _silent divergence_, such
as a loop that waits for a condition that nothing will change. The lower layers cannot tell the two
apart: over {name}`Option` a run that never ends keeps nothing, and over the log base it loses even
the events it recorded ({ref "bases"}[The bases]). A language may also ask something of each
activation, one run of a function from its call to its return ({ref "ideas-calls"}[Calls]): that
it makes progress, or that it returns.

The trace layer works on the trace base `T E` ({name}`FVM.T`), whose runs keep their events
even when they never end ({ref "bases-the-trace-base-t"}[The trace base `T`]). In brief:

- a run of `T E α` is `ret l a`, which halted after emitting the list `l`, with the result `a`, or
  `div u`, which has no result;
- its stream `u : Nat → Option E` gives the event at each index, or {name Option.none}`none` where
  the event is not known; `Str.ofList l` is the list `l`, then nothing known;
- runs are ordered by what they know of one trace: `div u` is below another run when that run
  knows every event that `u` knows, at the same index; a halted run is below only itself, and the
  bottom is the {name FVM.T.div}`div` of the stream that knows nothing;
- a loop's run is the supremum of its approximations, such as the loop run for at most `k` steps
  ({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]). When the loop never
  ends, none of them has a result, and its run is the {name FVM.T.div}`div` of every event they
  emit. So in the run of a loop, an unknown index is one that no approximation fills: an event
  never emitted;
- a weakest precondition reads the history, the events emitted before the run;
- a divergence postcondition says what a run that never ends must satisfy, read on the history
  followed by the run's stream. {name}`FVM.DivPost.eventful` asks every index to be known, so the
  run emits forever; {name}`FVM.DivPost.total` holds of no stream.

The layer has four parts:

:::table +header
*
  * part
  * what it gives
*
  * Classifying runs
  * the runs that programs build halt, diverge silently, or diverge emitting forever, and the run
    itself, its events and any result, tells which
*
  * Step sequences
  * a run read one step at a time, with no monad, and a rule that excludes silent divergence with
    a quantity that falls at each step that emits nothing; a run that ends without a bad result,
    a rule that proves it, and a check that may prove or refute it; a run whose every state meets
    a property, an exact invariant rule, and a search that may refute it or, for a run that halts,
    prove it
*
  * Requirements of activations
  * when an activation fails to make progress or to return, and a rule that proves, one activation
    at a time, that each activation required to make progress makes it or waits on a deeper one
    allowed to run forever
*
  * The machine over the trace base
  * the machine's run read one step at a time, so that the earlier parts apply to calls; a loop
    that runs millions of steps; and what a run with a limit on its resources emitted before it
    stopped
:::

```lean -show
namespace TraceLayer
```

```lean
open Lean.Order Std.WP FVM
variable {E α β : Type}
```

*The running example.* The machine layer's `down`
({ref "machine-layer-frames-and-primitives"}[Frames and primitives]): a call of `n` calls `n - 1`,
down to `0`, and each activation returns one more than its callee, so the call of `n` returns `n`.
Here each activation also emits its argument when it starts. Three variants differ only in what
the activation of `0` does:

- it _returns_ `0`, so the run of `down 2` emits `2`, `1`, `0`, and halts with the result `2`;
- it _waits_, looping silently, so the run emits `2`, `1`, `0` and then nothing: its value is
  `div (Str.ofList [2, 1, 0])`;
- it _serves_, looping and emitting `0` at each round: its value is `div u`, where `u` lists `2`
  and `1`, then `0` at every later index.

On the log base the last two mean the same, no result and no event; on the trace base the second
diverges silently and the third eventfully. The example recurs in every part; its Lean definition
is in {ref "trace-layer-the-monad-semt"}[The monad `SemT`].

# Classifying runs
%%%
tag := "trace-layer-classifying-runs"
%%%

The value of a run that a program builds tells how the run ends: it halts, diverges silently, or
diverges eventfully. The one fact this needs is that such a run has no gap.

## Traces without gaps
%%%
tag := "trace-layer-traces-without-gaps"
%%%

A trace has a gap where an unknown index comes before a known one
({ref "bases-events-histories-and-streams"}[Events, histories and streams]). A trace without gaps
is a finite list followed by nothing, or a stream known at every index
({name}`FVM.Str.GapFree.cases`), and a run has no gap when its trace has none
({name}`FVM.T.GapFree`).

A stream is any function from indices, so a value written as a {name FVM.T.div}`div` may have a
gap, but no command of the base builds one. Three facts carry the absence of gaps to loops:

- a halted run has none, since its trace is a list, so neither has `pure a` nor
  {name FVM.T.emit}`emit`;
- bind keeps the property: it puts the finite trace of a halted run in front of the next run;
- the property is _admissible_: it holds of the supremum of a chain of runs without gaps. Were an
  index known in the supremum after an unknown one, the element that knows it, having no gap,
  would know the earlier index too, and so would the supremum.

The base layer's {name}`FVM.iter_closed` turns such facts into one about loops
({ref "base-layer-using-the-base-layer"}[Using the base layer]): every loop whose step has runs
without gaps has none either ({name}`FVM.T.iter_gapFree`).

## Three kinds of run
%%%
tag := "trace-layer-three-kinds-of-run"
%%%

A run without gaps is one of three kinds ({name}`FVM.T.classify`). It halts, `ret l a`; it
diverges silently, `div (Str.ofList l)`; or it diverges eventfully, `div u` with `u` known at
every index. For a loop whose step has runs without gaps:

```lean
example {S R : Type} (step : S → T E (S ⊕ R)) (h : ∀ s, (step s).GapFree) (s : S) :
    (∃ l r, iter step s = .ret l r) ∨ (∃ l, iter step s = .div (Str.ofList l)) ∨
      (∃ u, iter step s = .div u ∧ ∀ n, u n ≠ none) :=
  T.classify (T.iter_gapFree step h s)
```

The three variants of the running example are the three kinds, in the order of the variants' list.

# Step sequences
%%%
tag := "trace-layer-step-sequences"
%%%

The runs of a loop whose step always halts can also be seen one step at a time, with no monad.
Event steps, their step sequences and the requirements of activations use only lists of events, in
modules that import nothing of the trace base ({ref "maintaining-layers-and-imports"}[Layers and
imports]): a language whose semantics is a step function gets them without any monad.
{ref "trace-layer-a-step-sequence-and-its-run"}[A step sequence and its run], the second form of
{ref "trace-layer-the-measure-rule-for-silent-steps"}[the measure rule], and
{ref "trace-layer-fvmtraceactivation"}[`FVM.Core.Trace.Activation`], which reads a silent divergence
of an activation off the run's value, read the run of an event step in the trace base.

## Event steps
%%%
tag := "trace-layer-event-steps"
%%%

An _event step_ `st : TStep E S R` ({name}`FVM.TStep`) is a step function with no monad,
`S → List E × (S ⊕ R)`. From a state, it emits a finite list of events, then continues with a new
state or leaves with a result. One _step_ is one application of it, from one state, and is silent
when its list is empty. By its type an event step gives exactly one next state or result at every
state.

The machine's step is one, on pairs of a configuration and the language's state
({ref "trace-layer-adequacy-of-the-machine"}[Adequacy of the machine]). A configuration
({ref "machine-layer-the-machine"}[The machine]) is a call `call c st`, a running frame
`exec fr st`, or a result `ret r st`, above the stack `st` of suspended frames, innermost first.
The run of `down 2` takes these steps; its frames are the suspended ones and the running one, or
the one that a call sets up:

:::table +header
*
  * configuration
  * its step
  * frames
*
  * `call 2 []`
  * sets up the frame `2`, emitting `2`
  * 1
*
  * `exec 2 []`
  * calls `1`, suspending `2`
  * 1
*
  * `call 1 [2]`
  * sets up the frame `1`, emitting `1`
  * 2
*
  * `exec 1 [2]`
  * calls `0`, suspending `1`
  * 2
*
  * `call 0 [1, 2]`
  * sets up the frame `0`, emitting `0`
  * 3
*
  * `exec 0 [1, 2]`
  * returns `0`, waits, or serves
  * 3
:::

The steps that call are silent. The variant that returns then steps silently to `ret 0 [1, 2]`,
where the frame `0` has returned `0`. From there each step pops a suspended frame, which returns one
more, through `ret 1 [2]` to `ret 2 []`, whose step leaves with `2`. The one that waits steps from
`exec 0 [1, 2]` back to itself, silently, forever; the one that serves does too, emitting `0` each
time.

The _step sequences_ of an event step are the states it goes through from a start, with the
events of each step.

- `Star s t s'` ({name}`FVM.TStep.Star`): finitely many steps lead from `s` to `s'`, and emit `t`.
- `Halts s t r` ({name}`FVM.TStep.Halts`): the run from `s` leaves with `r`, and emits `t`.
- `Diverges s` ({name}`FVM.TStep.Diverges`): the run from `s` takes infinitely many steps.
- `SilentForever s` ({name}`FVM.TStep.SilentForever`): it takes infinitely many silent steps, so it
  is silent forever from `s`.
- `ReachesSilentDiv s` ({name}`FVM.TStep.ReachesSilentDiv`): it reaches a state from which it is
  silent forever, that is, it diverges silently.

The first two are inductive; the next two are coinductive, defined with Lean's keyword
`coinductive`: a state satisfies one when it can always take one more step by its rule. A run that
halts does not diverge, since the step gives only one next state or result, and a run that does
not halt diverges, since the step always gives one:

```lean -show
section Steps
```

```lean
variable {S R : Type} (st : TStep E S R)

example {s : S} {t : List E} {r : R} (h : st.Halts s t r) : ¬ st.Diverges s :=
  TStep.not_diverges_of_halts st h

example {s : S} (h : ¬ ∃ t r, st.Halts s t r) : st.Diverges s :=
  TStep.diverges_of_not_halts st h
```

## A step sequence and its run
%%%
tag := "trace-layer-a-step-sequence-and-its-run"
%%%

The run of an event step from a state `s` has a _value_ in the trace base, `st.run s`
({name}`FVM.TStep.run`): the least fixpoint {name}`FVM.iter` of `st.toT` ({name}`FVM.TStep.toT`).
Here `st.toT s` is one step read as a value of the trace base, which emits the step's events and
halts with the next state or the result. The step sequence and the run's value agree:

- the value is `ret t r` exactly when the step sequence halts with `t` and `r`;
- the value is the bottom exactly when the run is silent forever from the start;
- the step sequence diverges silently exactly when the value is the {name FVM.T.div}`div` of a
  finite list ({name}`FVM.TStep.reachesSilentDiv_iff_finite`).

So silent divergence, coinductive on the step sequence, is also a property of the run's value,
which a weakest precondition can state
({ref "trace-layer-the-measure-rule-for-silent-steps"}[The measure rule for silent steps]).

```lean
example (s : S) : st.ReachesSilentDiv s ↔ ∃ t, st.run s = .div (Str.ofList t) :=
  TStep.reachesSilentDiv_iff_finite st s
```

Each `st.toT s` halts, so the run's value has no gap, and it diverges eventfully exactly when the
step sequence diverges without diverging silently ({ref "trace-layer-fvmtraceclassify"}[reference]).

*Design.* The trace holds events only; which steps are silent lives in the step sequence.
Recording silent steps in the trace would repeat the step sequence, and would still not say which
activation is silent, which the next part needs.

## The measure rule for silent steps
%%%
tag := "trace-layer-the-measure-rule-for-silent-steps"
%%%

The measure rule {name}`FVM.TStep.not_reachesSilentDiv_of_measure` excludes silent divergence. It
takes an invariant `Inv` that every step keeps and a measure `μ : S → Nat` that decreases on every
silent step. A step that emits may raise the measure, so the rule accepts a run that never ends if
it keeps emitting:

```lean
example (Inv : S → Prop) (μ : S → Nat)
    (hinv : ∀ s s' es, Inv s → st s = (es, .inl s') → Inv s')
    (hdec : ∀ s s', Inv s → st s = ([], .inl s') → μ s' < μ s) (s : S) (hs : Inv s) :
    ¬ st.ReachesSilentDiv s :=
  TStep.not_reachesSilentDiv_of_measure st Inv μ hinv hdec s hs
```

The total rule of {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`] asks more, a
measure that every step that continues decreases, and concludes more: the loop halts.

*The rule on the running example.* Let `μ` be `0` at a call and the number of frames elsewhere.
Each silent step of `down` decreases it: a step that calls, and in the variant that returns, the
step from `exec 0 st` to `ret 0 st` and each step from a result to the next, with one frame fewer.
Setting up a frame raises `μ`, and the serving loop's step keeps it, which both may, since they
emit. So, with `Inv` true, the rule proves that the variants that return and serve never diverge
silently. In the one that waits, the silent step from `exec 0 [1, 2]` back to itself decreases no
measure: that run does diverge silently.

The absence of silent divergence is also a weakest precondition of the run, with the divergence
postcondition {name}`FVM.DivPost.eventful` ({name}`FVM.TStep.not_reachesSilentDiv_iff_wp`).
Fixpoint induction proves a property of a least fixpoint by proving it of the bottom and carrying
it through the body and through suprema. Here it fails at its base case: the bottom emits nothing,
so it does not emit forever ({name}`FVM.T.not_adm_wp_eventful`;
{ref "bases-admissibility-decides-the-proof-method"}[Admissibility decides the proof method]).

Since fixpoint induction fails, the measure rule has a second form, which concludes this weakest
precondition, a fact of the program logic that composes with the other triples of a proof. Its
premise is one triple per step, about `st.toT s` and from the empty history, so that the final
history is what the step emitted.

The triple's postcondition `TStep.EventfulPost Inv μ s` ({name}`FVM.TStep.EventfulPost`) asks of a
step that continues with `s'` after emitting `h'` that `Inv s'` holds and, if `h'` is empty, that
`μ s' < μ s`; its divergence postcondition is {name FVM.DivPost.total}`DivPost.total`, since
`st.toT s` halts. Once {name}`FVM.TStep.toT` is unfolded, `vcgen`, the tactic that walks a program
and leaves plain goals, its verification conditions
({ref "ideas-verification-conditions"}[Verification conditions]), reduces each triple to one
verification condition about the step `st s`:

```lean
example (Inv : S → Prop) (μ : S → Nat)
    (hvc : ∀ s, Inv s →
      Triple (st.toT s) (fun h => h = []) (TStep.EventfulPost Inv μ s) DivPost.total)
    (s : S) (hs : Inv s) (h : List E) : wp (st.run s) (fun _ _ => True) DivPost.eventful h :=
  TStep.wp_eventful_of_measure_vc st Inv μ hvc s hs h
```

## Terminating step sequences
%%%
tag := "trace-layer-terminating-step-sequences"
%%%

Termination asks more than the absence of silent divergence: the step sequence must end, and not
with a result that the language counts as an error. The step sequence of an event step from a state
`x` _terminates_, `Terminates bad x` ({name}`FVM.TStep.Terminates`), when it halts with a result `r`
that the language's predicate `bad` does not pick. On the machine, the result of a step sequence is
how the run ended, a value or an outcome, with the state at that point. The machine's termination
judgement lifts the language's predicate on outcomes to these results, so it picks the outcomes that
are errors, such as undefined behaviour, and never a value
({ref "effects-layer-proving-termination"}[Proving termination]).

The step gives one next state or result, so a step sequence terminates exactly when it does not
diverge, silently or with events, and does not halt with a bad result
({name}`FVM.TStep.terminates_iff`). Termination thus excludes every silent divergence of the run.
The next part adds requirements on each activation, one run of a function from its call to its
return. Termination also excludes every silent divergence of an activation, whatever the
requirements, and every activation that owes a return and does not return, when the results that do
not count as a return are bad for termination too
({ref "trace-layer-activations-that-owe-a-return"}[Activations that owe a return]). In the running
example, the variant that returns terminates. The variants that wait and serve do not, though the
one that serves never diverges silently.

```lean
example {bad : R → Prop} {x : S} :
    st.Terminates bad x ↔ ¬ st.Diverges x ∧ ∀ t r, st.Halts x t r → ¬ bad r :=
  TStep.terminates_iff
```

*The measure rule for termination.* {name}`FVM.TStep.terminates_of_measure_wf` takes an invariant
and a measure in a well-founded order ({ref "logic-layer-well-founded-measures"}[Well-founded
measures]). Every step that continues from a state of the invariant must reach the invariant again
and decrease the measure, silent or not; no step from a state of the invariant may halt with a bad
result. The step sequence then terminates from every state of the invariant:

```lean
example {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel) {bad : R → Prop}
    (Inv : S → Prop) (μ : S → W)
    (hnext : ∀ x x' es, Inv x → st x = (es, .inl x') → Inv x' ∧ rel (μ x') (μ x))
    (hret : ∀ x es r, Inv x → st x = (es, .inr r) → ¬ bad r) :
    ∀ x, Inv x → st.Terminates bad x :=
  TStep.terminates_of_measure_wf hwf Inv μ hnext hret
```

The rule for silent steps lets a step that emits raise its measure, so it accepts the serving loop;
this rule does not, and concludes that the run ends. On the machine the state of the event step is
the configuration together with the language's state, so the measure may read both, such as a
counter kept in memory.

*Checking termination.* Running a step sequence settles termination only if it halts.
{name}`FVM.TStep.check` runs at most a given number of steps, its fuel; if the run has not halted
by then, it searches the states the run went through for one that comes back. Its verdicts:

- `halts r`: the run halts with `r` within the fuel, so it terminates exactly when `r` is not bad;
- `lasso lead n`: the state reached after `lead` steps comes back after `n > 0` more steps. A
  _lasso_, a finite stem followed by a cycle, is a divergence, with or without events, so the run
  does not terminate;
- {name FVM.TStep.Verdict.unknown}`unknown`: neither within the fuel.

A lasso that the search reports is run again before the check returns it, so the verdict is sound
however the search found it, and the search itself needs no proof. The search compares states, so
it needs a decidable equality on them. In the running example, the variants that wait and serve
come back to `exec 0 [1, 2]` one step after reaching it: both runs are lassos.

```lean
example [DecidableEq S] {bad : R → Prop} {x : S} {fuel lead n : Nat}
    (h : st.check fuel x = .lasso lead n) : ¬ st.Terminates bad x :=
  TStep.not_terminates_of_check_lasso h
```

*Limits.* The check is incomplete. A run that never comes back to a state, such as one whose counter
grows forever, is never refuted, and a run longer than the fuel is never proved. On the machine of
the semantic monad, whose run depends on the oracles, one step sequence is the run at one oracle, so
a check speaks for that oracle only ({ref "effects-layer-proving-termination"}[Proving
termination]).

## Safe step sequences
%%%
tag := "trace-layer-safe-step-sequences"
%%%

Some claims about a program are not about how its run ends but about every state it passes
through: a call that must never be reached, a resource that must never run out, a check that every
step passes. The step sequence of an event step from a state `x` is _safe_ for a property of states
`G`, `Always G x` ({name}`FVM.TStep.Always`), when every state that it reaches, after any finite
number of steps, meets `G`. A run that never ends is covered too, prefix by prefix. The step is a
function of the state, so a property of the step from a state is a property of that state: `G y`
may say that the step from `y` does not halt with a bad result, and safety then speaks of every end
of the run ({name}`FVM.TStep.always_end_iff`).

*The invariant rule.* An _invariant_ is a property of states that holds at `x` and that every step
that continues keeps; one that implies `G` proves safety ({name}`FVM.TStep.Always.of_inv`). The
rule is exact: the states that the run reaches form such an invariant, so safety holds exactly when
one exists. On the machine the state of the event step is the configuration together with the
language's state, so the invariant may read both, such as the frames above a given point of the
stack or a count kept in memory.

```lean
example {G : S → Prop} {x : S} :
    st.Always G x ↔ ∃ Inv : S → Prop, Inv x ∧
      (∀ y y' es, Inv y → st y = (es, .inl y') → Inv y') ∧ ∀ y, Inv y → G y :=
  TStep.always_iff_inv
```

*Searching for a counterexample.* {name}`FVM.TStep.findReach` runs at most a given number of steps
that continue, its fuel, and stops at the first state that a Boolean test `p` picks or at a step
that halts, testing each state before taking its step. Its verdicts:

- `hit t y`: the run reaches `y` after the events `t`, and `p` picks `y`. The hit is a prefix of the
  run ({name}`FVM.TStep.findReach_hit`), so it refutes safety for every property that the states
  `p` picks break;
- `clear r`: the run halts with `r` and `p` picks no state that it reaches, so the run is safe for
  the states that `p` does not pick ({name}`FVM.TStep.findReach_clear`);
- {name FVM.TStep.ReachVerdict.unknown}`unknown`: neither within the fuel.

More fuel keeps a verdict other than {name FVM.TStep.ReachVerdict.unknown}`unknown`
({name}`FVM.TStep.findReach_mono`), and the search is exact. It hits with enough fuel exactly when
the run reaches a state that `p` picks ({name}`FVM.TStep.findReach_hit_iff`), though not always
that state: since it stops at the first state that `p` picks, the state it reports may come before
it. With enough fuel, it is clear with `r` exactly when the run halts with `r` and reaches no state
that `p` picks ({name}`FVM.TStep.findReach_clear_iff`). A run that never ends is never proved safe
by it, only refuted. On the machine of the semantic monad, one step sequence is the run at one
oracle, so a hit speaks for that oracle and a claim of safety asks the search of each
({ref "effects-layer-safety-after-a-setup"}[Safety after a setup]).

Safety, its invariant rule and the search are provisional: young proof tools that a release may
still change without an alias ({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in
step with FVM]).

# Requirements of activations
%%%
tag := "trace-layer-activations-that-owe-progress"
%%%

A language may require each activation of some functions to make _progress_, that is, to emit an
event, return, or end the run within finitely many steps from each state where it is live; or it
may require it to _return_.
Neither is the absence of silent divergence of the whole run:

- progress asks less. Only the activations that the language requires to make progress count, and
  such an activation may wait forever on a callee that the language allows to run forever;
- return asks something else. An activation that emits events forever never returns, yet the run
  never diverges silently.

Both are read one activation at a time, on an event step whose states have a depth.

## Depths and requirements
%%%
tag := "trace-layer-depths-and-requirements"
%%%

A _depth_ `dep : S → Nat` counts the frames of a state; on the machine it is
{name}`FVM.MState.depth`, the last column of the table in {ref "trace-layer-event-steps"}[Event
steps].

```lean
variable (dep : S → Nat)
```

Four notions rest on the depth:

- the _activation at depth `k`_ of a state is the one whose frame is the `k`-th, counting from the
  outermost, at depth 1;
- it is _live_ when `k` is at most the depth: it runs, waits for callees, or is being set up;
- the activation at depth 0 stands for the whole run, live at every state, so that a requirement
  can also be put on the run itself;
- the depth _falls under_ `k` when a step lands at a depth less than `k`: the activation at depth
  `k` returns, with any deeper ones, as when an exception leaves several activations at once.

The definitions follow one activation along a part of the run where the depth never falls under
`k`. On the machine it stays the same activation there, since another can take its place only
after it returns. In the run of `down 2`, the activations of `2`, `1` and `0`, named by their
arguments, are at depths 1, 2 and 3; in the variants that wait and serve, all three stay live
forever from `exec 0 [1, 2]`.

_Progress_ of the activation at depth `k` is an event, a return of the activation, or the end of
the run, within finitely many steps ({name}`FVM.TStep.MakesProgress`). The steps of its callees
count as its own, so the events of a callee are progress of its caller: from `exec 2 []`, the
activation of `2` makes progress within two steps, when its callee emits `1`.

In the names of this part, _above_ depth `k` means at depth `k` or more, inside the activation at
depth `k`. `SilentAbove k x` ({name}`FVM.TStep.SilentAbove`) says that from `x` the run is _silent
forever above_ depth `k`: no step emits an event, the run never ends, and the depth never falls
under `k`. It is exactly the lack of progress. Progress rules it out:

```lean
example {k : Nat} {x : S} (h : TStep.MakesProgress st dep k x) : ¬ TStep.SilentAbove st dep k x :=
  h.not_silentAbove
```

Conversely, an activation that never makes progress is silent forever above its depth
({name}`FVM.TStep.silentAbove_of_not_makesProgress`), so the definitions that follow use
{name FVM.TStep.SilentAbove}`SilentAbove`, which a proof takes apart one step at a time. It implies
that the run is silent forever:

```lean
example {k : Nat} {x : S} (h : TStep.SilentAbove st dep k x) : st.SilentForever x :=
  h.silentForever
```

`DivAbove k x` ({name}`FVM.TStep.DivAbove`) is `SilentAbove k x` with events allowed: the
activation at depth `k` never returns. From `exec 0 [1, 2]`, the run that waits is silent forever
above depths 0 to 3; the one that serves stays above them, emitting.

A language states its requirements by two predicates on the activation at depth `k` of a state
`x`: `owes k x` says that it _owes_ progress, and `exempt k x` that it is _exempt_, allowed to run
forever, silent or not. They sort activations into three classes:

- one that owes progress is held to it;
- one that is exempt may run forever, and may excuse its callers
  ({ref "trace-layer-excuses"}[Excuses]);
- one that is neither owes nothing, and its silence excuses no caller.

An exempt activation should owe no progress; FVM reads what an activation owes from `owes` alone,
so one that is both is held to its requirement, and still excuses its callers. The predicates read
the state, since an event step knows no functions: a language reads the function off the frame at
depth `k`, so a requirement that comes from the function stays the same while the activation
runs.

In the running example, here and in the rest of this part, let the language exempt the
activation of `0`, which it allows to wait forever, have those of `1` and `2` owe progress, and the
whole run, at depth 0, owe nothing.

## Excuses
%%%
tag := "trace-layer-excuses"
%%%

An activation that owes progress may call a function that the language allows to run forever, and
wait on it forever, silently, through no fault of its own. Its requirement must not forbid that
call, so the callee _excuses_ it.

Which exempt activations may excuse is the _reading of the excuse_, an {name}`FVM.Excuse`;
`rd.Covers k d` ({name}`FVM.Excuse.Covers`) says that under the reading `rd` an exempt activation
at depth `d` can excuse the one at depth `k`. The two readings model two rules a language may have:

- under the _direct_ reading, {name}`FVM.Excuse.direct`, only the direct callee can, `d = k + 1`:
  an activation may wait forever only on a call it makes itself, so it answers for its callees
  that are not exempt, and for what they wait on;
- under the _transitive_ reading, {name}`FVM.Excuse.transitive`, any deeper activation can,
  `k + 1 ≤ d`: an activation is not at fault while what it waits on, however deep, is allowed to
  run forever.

A language's definition may leave the choice open, so FVM states both. Both readings cover the
direct callee:

```lean
example (rd : Excuse) (k : Nat) : rd.Covers k (k + 1) :=
  Excuse.covers_succ rd k
```

`Excused exempt rd k x` ({name}`FVM.TStep.Excused`) says that the activation at depth `k` is
excused from `x`: the run from `x` reaches a state `y` where an exempt activation, at a depth `d`
that `rd` covers, never returns, `DivAbove d y`. That exempt activation may already run at `x`.

Wherever FVM uses the excuse, the activation is silent forever above its depth from `x`, so the
run from `x` to `y` stays inside it: the exempt activation runs on its behalf.

In the running example's run that waits, the exempt activation of `0`, at depth 3, never returns
from `exec 0 [1, 2]`. It excuses its direct caller, the activation of `1`, under both readings, and
the activation of `2` under the transitive reading only, since the direct callee of `2` is not
exempt.

## Silent divergence of an activation
%%%
tag := "trace-layer-silent-divergence-of-an-activation"
%%%

`ActSilentDivAt k x₀` ({name}`FVM.TStep.ActSilentDivAt`) says that the activation at depth `k`
_diverges silently_: the run from `x₀` reaches a state where that activation is live, owes
progress, is silent forever above its depth, and is not excused. That state may be any state
reached while the activation is live, also one where it waits for a callee: events emitted
earlier, by the activation or its callees, do not make up for the silent part that starts there.
`ActSilentDiv x₀` ({name}`FVM.TStep.ActSilentDiv`) says that some activation diverges silently.

In the running example's run that waits, the activation of `2` diverges silently under the direct
reading, from `exec 0 [1, 2]`, and under the transitive reading no activation does. Had the
language required progress of the activation of `0` instead of exempting it, that activation would
diverge silently under both readings, since nothing deeper excuses it.

The direct reading excuses less, so it finds more silent divergences: one under the transitive
reading is one under both ({name}`FVM.TStep.ActSilentDiv.of_transitive`). A proof that excludes
them under the direct reading thus holds under both, whichever one the language means.

A silent divergence of an activation is a silent divergence of the run, so every proof that the
run does not diverge silently excludes it too:

```lean
example {owes exempt : Nat → S → Prop} {rd : Excuse} {x₀ : S}
    (h : TStep.ActSilentDiv st dep owes exempt rd x₀) : st.ReachesSilentDiv x₀ :=
  TStep.ActSilentDiv.reachesSilentDiv h
```

The converse fails: under the transitive reading, the run that waits diverges silently, and no
activation does ({ref "trace-layer-how-the-parts-fit"}[How the parts fit]).

*Steps that count as progress.* A language may count as progress some steps that emit nothing,
such as an atomic access through which other threads may observe the activation. A predicate
`prog` on states picks them: `prog s` says that the step from `s` is one. From `x` the run is then
_quiet forever above_ depth `k`, `QuietAbove prog k x` ({name}`FVM.TStep.QuietAbove`), when it is
silent forever above `k` and no state it reaches meets `prog`. The _quiet divergence_ of an
activation, {name}`FVM.TStep.ActQuietDiv`, is its silent divergence with
{name FVM.TStep.QuietAbove}`QuietAbove` in place of {name FVM.TStep.SilentAbove}`SilentAbove`. Had
the language of the running example counted the step of the wait as progress, as it may for a wait
that reads a flag another thread can set, no activation of the run that waits would diverge
quietly.

A quiet divergence is a silent one ({name}`FVM.TStep.ActQuietDiv.actSilentDiv`), so every proof
that excludes the silent divergence of activations excludes it too; when no step counts, the two
are the same. The more steps count, the fewer quiet divergences: where a language's definition
leaves open which steps count, the quiet divergences that every reading finds are those of a
reading that counts the steps of all the others. A hit of the search of
{ref "trace-layer-finding-a-silent-cycle"}[Finding a silent cycle] is a quiet divergence when none
of the cycle's states meets `prog`, which {name}`FVM.TStep.cycleQuiet` checks.

*Requirements on a region.* A language may require progress of one loop of an activation rather
than of the whole activation: the requirement is owed while the activation runs the loop, and met
each time the loop ends, though the activation goes on. Read on the whole activation, such a
requirement binds until the activation returns, so a run that leaves the loop and comes back
forever, silently, diverges silently, though each execution of the loop ended. A predicate
`stay k x y` gives the requirement's _region_: the requirement that the activation at depth `k`
owes at `x` still binds at `y`. From `x` the run is then quiet forever above `k` _in the region_,
`QuietIn prog stay k x` ({name}`FVM.TStep.QuietIn`), when it is quiet forever above `k` and every
state it reaches is in the region. The quiet divergence of an activation in the region of its
requirement, {name}`FVM.TStep.ActQuietDivIn`, is its quiet divergence with
{name FVM.TStep.QuietIn}`QuietIn` in place of {name FVM.TStep.QuietAbove}`QuietAbove`.

With the whole activation as the region, `stay` always true, the quiet divergence in the region is
the quiet divergence ({name}`FVM.TStep.actQuietDivIn_top_iff`). Whatever the region, it is a quiet
divergence, so every proof that excludes the silent divergence of activations excludes it too; the
wider the region, the more quiet divergences in it. Leaving the region cannot be a step of `prog`
instead: `prog` reads the state alone, for every activation at once, so a callee that leaves a
region of its own would count as progress of its caller, whose requirement still binds.

One predicate states the requirements of several regions when the regions are nested or disjoint,
as the natural loops of a function are. At a state in two nested regions that both owe progress, a
run that stays in the inner region forever stays in the outer one too, so the outer requirement
alone decides whether one of them is broken: `stay k x y` says that `y` is in the largest region
that contains `x`.

*Limits.*
- A silent divergence of an activation is a property of the step sequence, not of the run's value,
  which records events and not depths. Two states whose runs have the same value can differ in it,
  as the test module `FVM.Tests.Core.Trace.Activation` shows, so no divergence postcondition
  expresses it in general. The next section proves its absence on the step sequence instead.
- Regions that overlap without being nested are read as their union. A run that moves forever,
  silently, between the parts that only one of the two contains stays in neither region forever,
  but in the union, so it is a quiet divergence in it. The claim is then stricter than the
  language's; an exact one names the requirement that each state owes.

## The per-activation rule
%%%
tag := "trace-layer-the-per-activation-rule"
%%%

To exclude silent divergence of activations, a proof shows, for each activation that owes progress
and each state `u` where it is live, that if the activation is silent forever above its depth at
`u`, it is excused there: `FrameOK k u` ({name}`FVM.TStep.FrameOK`). The _per-activation rule_
{name}`FVM.TStep.activation_ok` proves this for one activation, from a state `x₀` at depth `k`, at
the end of every _stretch_ `StarAbove k x₀ t u` ({name}`FVM.TStep.StarAbove`): a finite run from
`x₀` to `u` that stays at depth `k` or more and emits `t`.

An _own_ state of the activation is one at depth `k`, and an _own_ step goes from an own state to
another. A _call_ is a step from an own state to depth `k + 1`; the callee returns at the first
later step back to depth `k`. The rule assumes that a step pushes at most one frame
({name}`FVM.TStep.UpByOne`), as a machine step does; then every state of a stretch is an own state
or inside a call made from one.

The premises, gathered in the structure {name}`FVM.TStep.ActivationPremises`, are about an
invariant `Inv` of the own states and a measure `μ` whose values lie in any well-founded relation,
such as a lexicographic order with a component per nested loop. From an own state that meets
`Inv`, the activation goes on in one of two ways, and four premises ask two things of each:

:::table +header
*
  * from an own state that meets `Inv`
  * reach a state that meets `Inv`, events allowed
  * if nothing is emitted, decrease `μ`
*
  * an own step
  * {name FVM.TStep.ActivationPremises.inv}`inv`
  * {name FVM.TStep.ActivationPremises.dec}`dec`
*
  * a call, the callee's stretch at depth `k + 1` or more, and the step back to depth `k`
  * {name FVM.TStep.ActivationPremises.invCall}`invCall`
  * {name FVM.TStep.ActivationPremises.decCall}`decCall`
:::

The fifth, the _call premise_ {name FVM.TStep.ActivationPremises.call}`call`, covers a callee that
never returns: when a call from an own state that meets `Inv` reaches, after a stretch at depth
`k + 1` or more that may emit, a state from which the callee is silent forever above its depth,
the activation at depth `k` must be excused there.

These premises suffice. From an own state where the activation is silent forever, each next step
is a silent own step or a call whose callee returns silently, both of which decrease `μ`. Since `μ`
cannot decrease forever, some callee never returns, and there the call premise gives the excuse. A
state inside a call is covered by the call premise if the callee never returns, and otherwise by
the own state the callee returns to. The rule:

```lean
example {exempt : Nat → S → Prop} {rd : Excuse} {k : Nat} {Inv : S → Prop} {α : Type}
    {r : α → α → Prop} (wf : WellFounded r) {μ : S → α}
    (hup : TStep.UpByOne st dep) (hc : TStep.ActivationPremises st dep r exempt rd k Inv μ)
    {x₀ : S} (h₀ : Inv x₀) (hk₀ : dep x₀ = k) :
    ∀ t u, TStep.StarAbove st dep k x₀ t u → TStep.FrameOK st dep exempt rd k u :=
  TStep.activation_ok wf hup hc h₀ hk₀
```

The call premise is discharged in one of three ways, each a lemma of the
{ref "trace-layer-fvmtracestepactivation"}[reference]:

- the callee is exempt there, and excuses its caller under both readings;
- the callee is never silent forever above its depth, so the case does not arise. Its progress
  gives this, and so does the rule applied to it when no activation is exempt, since nothing can
  then excuse it;
- under the transitive reading only, the callee is excused itself, as the rule applied to it
  gives: what excuses the callee is deeper than the caller too, though not the caller's direct
  callee.

*The rule on the running example.* In the variant that returns, take the activation of `2` from
`call 2 []`, with `Inv` true everywhere. Its one own step emits `2`, and its one call is followed by
a callee that emits `1`, so no own step is silent, and no call with its callee's stretch and the
step back is: {name FVM.TStep.ActivationPremises.dec}`dec` and
{name FVM.TStep.ActivationPremises.decCall}`decCall` ask nothing, and `μ` can be constant. The call
premise holds by the second way, since every run of this variant halts. Per activation, a callee's
events are its caller's progress, and a return leaves the activation, so the premises never judge
alone the silent calls and returns on which the whole-run measure had to decrease.

In the variant that waits, with an `Inv` that fixes the activation's argument, the call premise of
the activation of `1` holds by the first way: its callee is exempt. That of the activation of `2`
holds by the third way under the transitive reading, and fails under the direct one, under which the
activation of `2` does diverge silently. Had the activation of `0` owed progress,
{name FVM.TStep.ActivationPremises.dec}`dec` would ask its silent step from `exec 0 [1, 2]` back to
itself to decrease `μ`, which no measure does.

The rule does not read `owes`. A language applies it to each activation that owes progress, from
the state where the activation starts, on the machine a configuration `call c st`, with an
invariant that its function meets there, and shows that each state where the activation is live
lies on a stretch from that start ({name}`FVM.TStep.Star.starAbove` helps). Then
{name}`FVM.TStep.not_actSilentDiv_iff` turns the results into the absence of
{name}`FVM.TStep.ActSilentDiv`. FVM does not take these steps for the machine: they depend on the
language's functions.

In a run from `call c []`, every activation but the whole run, at depth 0, starts at a call
configuration of the run, so the rule reaches all the others. A language that has the whole run owe
progress proves directly that it is excused wherever the run is silent forever, which, when nothing
is exempt, is the absence of silent divergence of the run
({ref "trace-layer-how-the-parts-fit"}[How the parts fit]).

*Recursion.* When the second or third way comes from the rule applied to the callee, the callee's
call premise needs the rule applied to the next callee, and so on: the language follows this chain
by an induction, on a bound on the depth of calls or a quantity that decreases at each call. A
recursion that calls deeper forever has none. If it goes silent, its activations that owe progress
diverge silently unless excused. If it keeps emitting, the second way comes from each callee's
progress, proved on the step sequence rather than by the rule. When the whole run never diverges
silently, a proof of that, by the measure rule for instance, excludes the silent divergence of every
activation at once, without the rule
({ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation]).

## Finding a silent cycle
%%%
tag := "trace-layer-finding-a-silent-cycle"
%%%

Running a program never shows that it diverges silently, since that run never ends; a proof can, and
so can a search whose hit is checked. A _silent cycle_ is a nonempty stretch of silent steps that
leads from a state back to itself and keeps the depth at that state's depth or more. If the run
reaches the cycle and the activation at that depth owes progress there, the cycle is a silent
divergence of that activation under both readings ({name}`FVM.TStep.actSilentDiv_of_cycle`): every
callee called inside the cycle returns, since the cycle comes back to its depth, so nothing excuses
the activation.

{name}`FVM.TStep.detect` searches the silent steps from a state for such a cycle, then checks the
cycle it found by running it again. A hit `some (lead, n)` says that `lead` silent steps from the
start reach a state whose activation at its own depth owes progress, and that comes back to itself
after `n` more silent steps, the depth never under its own. Only the check matters for soundness: a
hit is a silent divergence of an activation ({name}`FVM.TStep.detect_sound`).

```lean
example [DecidableEq S] {owes : Nat → S → Bool} {exempt : Nat → S → Prop} {rd : Excuse}
    {x₀ x : S} {t : List E} {fuel : Nat} {w : Nat × Nat} (hreach : st.Star x₀ t x)
    (h : TStep.detect st dep owes x fuel = some w) :
    TStep.ActSilentDiv st dep (owes · · = true) exempt rd x₀ :=
  TStep.detect_sound hreach h
```

In the running example's run that waits, the step from `exec 0 [1, 2]` back to itself is a silent
cycle of one step, at depth 3. Had the activation of `0` owed progress, the search started there
would find it, once the language gives its configurations a decidable equality.

*Limits.* The search is incomplete. It misses a silent divergence that never comes back to a
state. It also checks only the activation at the cycle's shallowest depth, which nothing in the
cycle can excuse; a shallower caller might be excused, which the search does not weigh. With the
requirements of this part, the activation of `0` owes nothing, so the search finds nothing,
although under the direct reading the activation of `2` diverges silently, as the test module
`FVM.Tests.Core.Trace.StepActivation` also shows.

## Activations that owe a return
%%%
tag := "trace-layer-activations-that-owe-a-return"
%%%

A language may also require an activation to return: `owesReturn k x` says that the activation at
depth `k` owes a return. The requirement is that control comes back to a caller, normally or by an
exception that pops several frames, so the activation _returns_ when the depth falls under `k`. It
also returns when the run halts while it is live with a result that counts. A predicate
`bad : R → Prop` picks the results that do not, which end the run without coming back to any
caller, such as an exit of the whole program; on the machine they may be outcomes, the stops of a
run ({ref "trace-layer-the-monad-semt"}[The monad `SemT`]).

No excuse applies here: the requirement is that control comes back, and a callee that never returns
keeps it, whoever is at fault. In the running example's run that waits, the activation of `1` is
excused from progress, yet does not return. Three predicates state the requirement:

- `NoReturn bad k x` ({name}`FVM.TStep.NoReturn`): from `x` the activation does not return. The run
  stays at depth `k` or more forever, events allowed (`DivAbove k x`), or it halts while the
  activation is live, with a result that `bad` picks;
- `ActNoReturn owesReturn bad x₀` ({name}`FVM.TStep.ActNoReturn`): the run reaches a live activation
  that owes a return and does not return;
- `Returns bad k x` ({name}`FVM.TStep.Returns`), the negation of
  {name FVM.TStep.NoReturn}`NoReturn` in inductive form: within finitely many steps the depth falls
  under `k`, or the run halts with a result that `bad` does not pick.

A language proves the requirement in one of two ways. The per-activation way proves
{name FVM.TStep.Returns}`Returns` for every live activation that owes a return, at every state the
run reaches ({name}`FVM.TStep.not_actNoReturn_of_returns`), by an induction on a measure for
instance; it serves a run meant never to halt, such as a server's. The other way needs the whole
run to halt with a result that `bad` does not pick, which is a return of every live activation
({name}`FVM.TStep.not_actNoReturn_of_halts`). In the running example's run that serves, the
activations of `0`, `1` and `2` never return.

```lean
example {owesReturn : Nat → S → Prop} {bad : R → Prop} {x₀ : S} {t : List E} {r : R}
    (hh : st.Halts x₀ t r) (hr : ¬ bad r) : ¬ TStep.ActNoReturn st dep owesReturn bad x₀ :=
  TStep.not_actNoReturn_of_halts hh hr
```

```lean -show
end Steps
```

# The machine over the trace base
%%%
tag := "trace-layer-the-machine-over-the-trace-base"
%%%

The machine of {ref "machine-layer-the-big-step-and-the-machine"}[The big step and the machine],
over the trace base and with primitives that never diverge, is the run of an event step.

## The monad `SemT`
%%%
tag := "trace-layer-the-monad-semt"
%%%

`SemT ε σ E` ({name}`FVM.SemT`) is the machine layer's monad `SemB ε σ B`, `ExceptT ε (StateT σ B)`
({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]), with the trace
base `T E` as `B`. A run has a state `σ`, emits events `E`, and may stop with an _outcome_ `ε`,
such as an error, which keeps the state; such a run halts in the trace base.

Its weakest precondition reads the state and the history, with three cases
({name}`FVM.SemT.wp_eq`): a result and an outcome are read at the history extended by the run's
trace, and a run that never ends by the divergence postcondition. So the exception postcondition
of a triple on {name}`FVM.SemT` is a pair `(EU, D)`, for the outcomes and for divergence.

`SemT.emit e` ({name}`FVM.SemT.emit`) is the command of the base, lifted, and `vcgen` knows its
triple:

```lean -show
section Machine
```

```lean
variable {ε σ C Fr R : Type} (F : FrameSem (SemT ε σ E) C Fr R)

example (e : E) (post : Unit → σ → List E → Prop) (Q : (ε → σ → List E → Prop) × DivPost E) :
    Triple (SemT.emit e : SemT ε σ E Unit) (fun s h => post () s (h ++ [e])) post Q :=
  SemT.emit_spec e post Q
```

The running example is a frame semantics over {name FVM.SemT}`SemT`, with no outcome, no state, and
events in `Nat`. An activation emits its argument when it starts, and `z` says what the activation
of `0` does:

```lean
/-- What the activation of `0` does in the running example. -/
inductive AtZero where
  /-- returns `0` -/
  | returns
  /-- loops silently -/
  | waits
  /-- loops, emitting `0` at each round -/
  | serves

/-- The machine layer's running example over the trace base: a call of `n` calls `n - 1`, down to
`0`, and each activation stepEmits its argument when it starts. -/
def down (z : AtZero) : FrameSem (SemT Empty Unit Nat) Nat Nat Nat where
  init n := do SemT.emit n; pure n
  fstep n :=
    if n = 0 then
      match z with
      | .returns => pure (.inr (.inl 0))
      | .waits => pure (.inl 0)
      | .serves => do SemT.emit 0; pure (.inl 0)
    else pure (.inr (.inr (n - 1, n)))
  resume _ r := pure (.inr (r + 1))
```

Read against the control decisions of a frame semantics: `.inr (.inl 0)` returns `0`, `.inl 0`
continues with the frame `0`, and `.inr (.inr (n - 1, n))` calls `n - 1`, suspended as `n`; given
the callee's result `r`, the suspended frame returns `r + 1`.

## Loop-free primitives
%%%
tag := "trace-layer-loop-free-primitives"
%%%

Rule 2 of {ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame
semantics] asks that the primitives of a frame semantics neither call nor loop. Adequacy needs
less: _primitives that never diverge_ ({name}`FVM.FrameSem.PrimsNoDiv`), whose run, on
{name}`FVM.SemT` and from every state, ends, possibly with an outcome ({name}`FVM.SemT.NoDiv`). A
primitive with an internal loop breaks rule 2, yet meets this need if the loop always ends. A
language proves it with one total triple per primitive, from every state. `vcgen` proves such a
triple for a primitive without loops; a loop of {name}`FVM.iter` inside a primitive needs a
measure, by the total rules of {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]:

```lean
example {Qi : Fr → σ → List E → Prop} {Qs : Fr ⊕ (R ⊕ (C × Fr)) → σ → List E → Prop}
    {Qr : Fr ⊕ R → σ → List E → Prop} {EU : ε → σ → List E → Prop}
    (hi : ∀ c, Triple (F.init c) (fun _ _ => True) Qi (EU, DivPost.total))
    (hs : ∀ fr, Triple (F.fstep fr) (fun _ _ => True) Qs (EU, DivPost.total))
    (hr : ∀ fr r, Triple (F.resume fr r) (fun _ _ => True) Qr (EU, DivPost.total)) :
    F.PrimsNoDiv :=
  FrameSem.primsNoDiv_of_triples F hi hs hr
```

On the effects layer's monad, the _walker_, a tactic that proves such a property by following the
code of each primitive, proves it instead, with no assertion to write
({ref "effects-layer-primitives-that-never-diverge-at-every-oracle"}[Primitives that never diverge
at every oracle]).

## Adequacy of the machine
%%%
tag := "trace-layer-adequacy-of-the-machine"
%%%

Each machine step is a run of the trace base. For every frame semantics `F`, the event step
`SemT.machineStep F` ({name}`FVM.SemT.machineStep`) reads it on pairs of a configuration and a
state. A machine step that halts gives its events and the next pair; an outcome ends the step
sequence, with the state at the throw.

A machine step that diverges has no next pair and no result, yet an event step must give one or
the other at every pair. It is read as a silent step to the same pair: the step sequence goes on
forever, as the run does, and no result or state is made up. The reading loses the events of the
diverging step: with a primitive that emits forever, the step sequence diverges silently while the
machine's run has an infinite trace, as the test module `FVM.Tests.Core.Trace.Adequacy` shows.

So the assumption {name}`FVM.FrameSem.PrimsNoDiv` cannot be left out. With it, no machine step
diverges, and _adequacy_ says that the machine's least fixpoint is the run of this event step
({name}`FVM.SemT.runM_run_eq`). So is the big step, from a call on the empty stack:

```lean
example (hF : F.PrimsNoDiv) (c : C) (s₀ : σ) :
    (callBig F c).run s₀ = (SemT.machineStep F).run (.call c [], s₀) :=
  SemT.callBig_run_eq hF c s₀
```

The primitives of the running example, built from {name Pure.pure}`pure` and
{name}`FVM.SemT.emit`, never diverge. Two steps of its event step, as in the table of
{ref "trace-layer-event-steps"}[Event steps]:

```lean
example : SemT.machineStep (down .returns) (.call 1 [2], ()) = ([1], .inl (.exec 1 [2], ())) :=
  rfl

example :
    SemT.machineStep (down .waits) (.exec 0 [1, 2], ()) = ([], .inl (.exec 0 [1, 2], ())) :=
  rfl
```

So every theorem about event steps applies to the machine and to the big step. A call diverges
exactly when its step sequence is infinite: no step hides a divergence, so the events of a callee
that never returns stay in the trace.

The absence of silent divergence of a call is also a weakest precondition of the big step. The
measure rule's second form, on `SemT.machineStep F`, proves it from one triple per step; fixpoint
induction cannot, as for any run ({ref "trace-layer-the-measure-rule-for-silent-steps"}[The
measure rule for silent steps]).

```lean
example (hF : F.PrimsNoDiv) (c : C) (s₀ : σ) :
    ¬ (SemT.machineStep F).ReachesSilentDiv (.call c [], s₀) ↔
      wp (callBig F c) (fun _ _ _ => True) ((fun _ _ _ => True), DivPost.eventful) s₀ [] :=
  SemT.callBig_not_reachesSilentDiv_iff_wp hF c s₀
```

The per-activation rule applies too, with the depth of the configuration as `dep`: one machine
step pushes at most one frame ({name}`FVM.SemT.machineStep_upByOne`).

```lean
example {exempt : Nat → MState C Fr R × σ → Prop} {rd : Excuse} {k : Nat}
    {Inv : MState C Fr R × σ → Prop} {α : Type} {r : α → α → Prop} (wf : WellFounded r)
    {μ : MState C Fr R × σ → α}
    (hc : TStep.ActivationPremises (SemT.machineStep F) (·.1.depth) r exempt rd k Inv μ)
    {x₀ : MState C Fr R × σ} (h₀ : Inv x₀) (hk₀ : x₀.1.depth = k) :
    ∀ t u, TStep.StarAbove (SemT.machineStep F) (·.1.depth) k x₀ t u →
      TStep.FrameOK (SemT.machineStep F) (·.1.depth) exempt rd k u :=
  TStep.activation_ok wf (SemT.machineStep_upByOne F) hc h₀ hk₀
```

*Design.* Adequacy is stated on {name}`FVM.SemT`, with no reader, since only how each machine step
runs in the trace base plays a part. A language whose internal choices are answered by oracles,
functions fixed before the run, keeps them in a reader around {name}`FVM.SemT`, and
{ref "machine-layer-fixing-the-reader"}[fixing the reader] gives the theorems at every value of
the oracles ({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads]).

## An executable driver
%%%
tag := "trace-layer-an-executable-driver"
%%%

The run of a loop, `iter step x`, is a least fixpoint
({ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]), which Lean computes,
when it halts, by its unfolding. The unfolding is not tail-recursive: a step's events go in front
of the rest of the run once the rest has returned. Nor is the unrolling {name}`FVM.iterFuel`. An
unrolling out of fuel ends with {name FVM.Stuck.stuck}`stuck`, the run with no result and no event,
which cannot be told apart from a run that never ends
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]). A run of millions of
steps, such as a differential test's, needs a driver whose recursive call is a tail call, which
the compiler turns into a jump.

{name}`FVM.Exec.loop` is that driver, for a step `step : X → T E (X ⊕ Y)` of the trace base. It runs
the step at most `n` times, its fuel, and appends the events of each step to an array. It tells
three ends apart ({name}`FVM.Exec.Halt`):

- {name FVM.Exec.Halt.done}`done`: the step left with a result, after the events in the array;
- {name FVM.Exec.Halt.outOfFuel}`outOfFuel`: the fuel ran out, at a state that it reports, with the
  events so far: a timeout;
- {name FVM.Exec.Halt.stuck}`stuck`: the step's value was a {name FVM.T.div}`div`, such as
  {name FVM.Stuck.stuck}`stuck`, and the driver stops rather than loop. A step that never
  diverges, such as the machine's step when the primitives never diverge
  ({ref "trace-layer-loop-free-primitives"}[Loop-free primitives]), never ends so.

A client often wants a statistic of a long run, such as its number of steps or the code it
covered, without keeping its states. An _observer_ `tap` gives it: the driver folds a _summary_
`π x` of each state, with the events of the state's step, into the observer's own accumulator.
The summary is taken before the step, so that, when the summary keeps no part of the state, the
step may still update the state _in place_, as compiled code does with a value of which it holds
the only reference ({ref "trace-layer-fvmtraceexec"}[`FVM.Core.Trace.Exec`]).

A finished driver is the fixpoint, for every step: its events extend the array it started with by
the fixpoint's trace, and its result is the fixpoint's ({name}`FVM.Exec.loop_done`). A driver out
of fuel has made a finite run of the step, read as an event step, to the state it reports
({name}`FVM.Exec.loop_outOfFuel`).

```lean
example {X Y O P : Type} (step : X → T E (X ⊕ Y)) (π : X → P) (tap : O → P → List E → O)
    (n : Nat) (acc out : Array E) (o o' : O) (x : X) (y : Y)
    (h : Exec.loop step π tap n acc o x = (.done out y, o')) :
    ∃ t, out.toList = acc.toList ++ t ∧ iter step x = .ret t y :=
  Exec.loop_done step π tap n acc o x out y o' h
```

The machine's step, `SemB.cstep (mstep F)` ({name}`FVM.SemB.cstep`), is a step of the trace base,
the one that `SemT.machineStep F` reads as an event step. Run by the driver for ten steps from
`call 2 []`, the variant of the running example that returns is done after nine, with the events
`2`, `1`, `0` and the result `2`. The two others run out of fuel at `exec 0 [1, 2]`, after the same
three events or after five more `0`s.

```lean
/-- The running example from the call of `2`, at most ten steps of the driver, no observer. -/
def run10 (z : AtZero) :=
  (Exec.loop (SemB.cstep (mstep (down z))) (fun _ => ()) (fun _ _ _ => ()) 10 #[] ()
    (.call 2 [], ())).1

example : run10 .returns = .done #[2, 1, 0] (.ok 2, ()) := rfl

example : run10 .waits = .outOfFuel #[2, 1, 0] (.exec 0 [1, 2], ()) := rfl

example : run10 .serves = .outOfFuel #[2, 1, 0, 0, 0, 0, 0, 0] (.exec 0 [1, 2], ()) := rfl
```

Notice that running out of fuel is a timeout, not a verdict: the driver cannot tell the run that
waits from one that would finish after more steps. The search of
{ref "trace-layer-finding-a-silent-cycle"}[Finding a silent cycle], started at the state where the
driver ran out of fuel, can, when the activation of `0` owes progress; so can a proof.

The library `Concurrency.Pool` runs a pool of threads through {name}`FVM.Exec.loop`
({ref "pool-layer-fvmconcurrencypoolrun"}[`FVM.Libraries.Concurrency.Pool.Run`]).

## Budgets on the trace base
%%%
tag := "trace-layer-budgets-on-the-trace-base"
%%%

A budget is the most of a resource, such as the frames on the stack, that a run may use
({ref "machine-layer-budgets-and-cuts"}[Budgets]). It gives a language two frame semantics, one
under the budget and one unbounded. With primitives that never diverge, each one's machine is the
run of its event step, and two facts about event steps relate them, one for each statement of
{ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness]:

- completeness: an unbounded run within the budget is the bounded run;
- soundness: a bounded run that does not overflow is the unbounded run.

The effects layer applies them ({ref "effects-layer-budgets-at-every-oracle"}[Budgets at every
oracle]).

Two event steps `st₁` and `st₂` _agree_ on a set of states `P` ({name}`FVM.TStep.AgreeOn`) when
from every state of `P` they take the same step, and a step that continues from a state of `P`
reaches one. A step sequence of either from a state of `P` is then one of the other, and the two
runs from it are equal ({name}`FVM.TStep.AgreeOn.run_eq`, by lockstep simulation). Completeness is
such an agreement: the bounded machine takes the unbounded machine's step at every configuration
that an unbounded run within the budget reaches. The requirements of activations transfer along an
agreement as well ({name}`FVM.TStep.AgreeOn.actSilentDiv`, {name}`FVM.TStep.AgreeOn.actNoReturn`),
so a claim that no activation diverges silently, or fails to return, carries from one machine to
the other from a configuration of `P`.

Soundness rests on a different hypothesis, asked at every state rather than on a set: `st₁` takes
`st₂`'s step or stops, leaving with a result of a class `stop`, such as the overflows. Then the run
of `st₁` is the run of `st₂`, or `st₁` stopped ({name}`FVM.TStep.run_eq_or_stops`):

```lean
example {S X : Type} {st₁ st₂ : TStep E S X} {stop : X → Prop}
    (h : ∀ x, st₁ x = st₂ x ∨ ∃ es r, st₁ x = (es, .inr r) ∧ stop r) (s : S) :
    st₁.run s = st₂.run s ∨
      ∃ l x l' r, st₂.Star s l x ∧ st₁ x = (l', .inr r) ∧ stop r ∧
        st₁.run s = .ret (l ++ l') r ∧ st₂.run s = T.prepend l (st₂.run x) :=
  TStep.run_eq_or_stops h s
```

In the second case the events of `st₁` before the step that stopped, `l`, are a prefix of the run
of `st₂`. A run of `st₁` that never stops is in the first case: a divergence of `st₁` is one of
`st₂`, with the same stream.

Take a variant of the running example's `down` that returns, with a count of frames in its state, an
overflow outcome, and a budget of two frames, charged when an activation starts. The bounded machine
takes the unbounded machine's steps until the call of `0`, where its own step overflows. Its events
before that step, `2` and `1`, are a prefix of the unbounded run's `2`, `1`, `0`.

*Design.* Both facts are about events, which only the trace base keeps for a run that never ends:
over the log base, the bounded run that overflowed shows its events but the unbounded run, which
never ends, shows none, so no prefix could be stated.

```lean -show
end Machine
```

# How the parts fit
%%%
tag := "trace-layer-how-the-parts-fit"
%%%

The layer reads silent divergence at three levels, each with its own proof of absence. Each level
implies the next, and the last two are equivalent for the run of an event step, so a proof at a
later level also excludes the earlier ones:

:::table +header
*
  * level
  * silent divergence
  * to the next level
  * proved absent by
*
  * an activation
  * {name}`FVM.TStep.ActSilentDiv`: a live activation that owes progress is silent forever above
    its depth, and not excused
  * implies it ({name}`FVM.TStep.ActSilentDiv.reachesSilentDiv`); the converse fails for an excused
    activation
  * the per-activation rule {name}`FVM.TStep.activation_ok`, for each activation that owes progress
*
  * the step sequence
  * {name}`FVM.TStep.ReachesSilentDiv`: the run reaches a state from which it is silent forever
  * equivalent to it ({name}`FVM.TStep.reachesSilentDiv_iff_finite`)
  * the measure rule {name}`FVM.TStep.not_reachesSilentDiv_of_measure`
*
  * the run's value
  * a {name FVM.T.div}`div` of a finite list: the weakest precondition with the divergence
    postcondition {name}`FVM.DivPost.eventful` fails
  * (none)
  * one triple per step and a measure ({name}`FVM.TStep.wp_eventful_of_measure_vc`), or a total
    triple
:::

Termination ({name}`FVM.TStep.Terminates`) excludes the three levels at once, and eventful
divergence too ({ref "trace-layer-terminating-step-sequences"}[Terminating step sequences]).
Adequacy ({name}`FVM.SemT.runM_run_eq`) carries the three levels to calls. When every activation
owes progress and none is exempt, the silent divergence of the activation at depth 0 is that of the
run ({name}`FVM.TStep.actSilentDivAt_zero_iff`).

# What the layer leaves open
%%%
tag := "trace-layer-what-the-layer-leaves-open"
%%%

- *Recursion.* The per-activation rule covers one activation; the induction over the activations
  of a recursion is the language's ({ref "trace-layer-the-per-activation-rule"}[The per-activation
  rule]).
- *A rule for returns.* A proof that an activation returns follows its steps up to the return; FVM
  has no rule for it like the per-activation rule.
- *Primitives that diverge.* Every theorem that relates the machine to its event step assumes
  primitives that never diverge ({ref "trace-layer-adequacy-of-the-machine"}[Adequacy of the
  machine]).
- *The driver.* Nothing is stated of a driver that ends stuck, and no theorem states the compiled
  order that lets a step update the state in place
  ({ref "trace-layer-fvmtraceexec"}[`FVM.Core.Trace.Exec`]).

```lean -show
end TraceLayer
```

# Reference
%%%
tag := "trace-layer-reference"
%%%

Modules `FVM.Core.Trace.*`, gathered by `FVM.Core.Trace`, one section each, except the modules of
the trace base, `FVM.Core.Trace.T`, `FVM.Core.Trace.Hist`, `FVM.Core.Trace.WP`,
`FVM.Core.Trace.Fuel`, `FVM.Core.Trace.Partial`, `FVM.Core.Trace.Erase` and `FVM.Core.Trace.View`,
which {ref "bases-reference"}[the bases chapter] lists: they import no module of this chapter. Every
section lists its main declarations, then shows the docstrings of the most important ones.

## `FVM.Core.Trace.Step`
%%%
tag := "trace-layer-fvmtracestep"
%%%

Event steps and their step sequences, with no monad
({ref "trace-layer-event-steps"}[Event steps]).

- {name}`FVM.TStep` `E S R`, and the step sequences {name}`FVM.TStep.Star` (with
  {name}`FVM.TStep.Star.trans` and {name}`FVM.TStep.Star.single`), {name}`FVM.TStep.Halts`,
  {name}`FVM.TStep.Diverges`, {name}`FVM.TStep.SilentForever` and
  {name}`FVM.TStep.ReachesSilentDiv`.
- {name}`FVM.TStep.not_diverges_of_halts` and {name}`FVM.TStep.diverges_of_not_halts`: the step
  gives exactly one next state or result.
- {name}`FVM.TStep.not_reachesSilentDiv_of_measure`, the measure rule;
  {name}`FVM.TStep.EmitsIndex`: the event at a given index is emitted within finitely many steps.
- {name}`FVM.TStep.halts_of_star`: a finite sequence, then a step that leaves.
- Two event steps that agree: {name}`FVM.TStep.AgreeOn`, with {name}`FVM.TStep.AgreeOn.symm`,
  {name}`FVM.TStep.AgreeOn.next`, {name}`FVM.TStep.AgreeOn.star` and
  {name}`FVM.TStep.AgreeOn.halts`.

Tests: `FVM.Tests.Core.Trace.Step` reads several steps as step sequences: one that halts, one that
emits forever and passes the measure rule, two that diverge silently, and one that needs a measure
that emitting steps raise, and two counting loops that agree up to a bound.

{docstring FVM.TStep}

{docstring FVM.TStep.Star}

{docstring FVM.TStep.Halts}

{docstring FVM.TStep.SilentForever}

{docstring FVM.TStep.ReachesSilentDiv}

{docstring FVM.TStep.Diverges}

{docstring FVM.TStep.not_reachesSilentDiv_of_measure}

{docstring FVM.TStep.AgreeOn}

## `FVM.Core.Trace.StepActivation`
%%%
tag := "trace-layer-fvmtracestepactivation"
%%%

The progress and return requirements of activations, on an event step with a depth
({ref "trace-layer-activations-that-owe-progress"}[Requirements of activations]).

- {name}`FVM.Excuse`, with {name}`FVM.Excuse.Covers` and its lemmas.
- Progress and runs above a depth: {name}`FVM.TStep.MakesProgress`,
  {name}`FVM.TStep.MakesProgress.not_silentAbove`; {name}`FVM.TStep.SilentAbove`,
  {name}`FVM.TStep.DivAbove`, {name}`FVM.TStep.StarAbove`, and their lemmas;
  {name}`FVM.TStep.UpByOne`.
- Silent divergence of an activation: {name}`FVM.TStep.Excused`, with
  {name}`FVM.TStep.Excused.mono_exempt`, {name}`FVM.TStep.ActSilentDivAt`,
  {name}`FVM.TStep.ActSilentDiv`, {name}`FVM.TStep.FrameOK`; {name}`FVM.TStep.actSilentDiv_iff`,
  {name}`FVM.TStep.actSilentDiv_iff_at`, {name}`FVM.TStep.ActSilentDiv.reachesSilentDiv`,
  {name}`FVM.TStep.ActSilentDiv.of_transitive`, {name}`FVM.TStep.not_actSilentDiv_iff`,
  {name}`FVM.TStep.not_actSilentDiv_of_not_owes`, and {name}`FVM.TStep.actSilentDivAt_zero_iff`, the
  activation at depth 0 against the whole run.
- Returns: {name}`FVM.TStep.NoReturn`, {name}`FVM.TStep.ActNoReturn`, {name}`FVM.TStep.Returns`;
  {name}`FVM.TStep.returns_iff`, {name}`FVM.TStep.Returns.not_silentAbove_of_starAbove`, and
  {name}`FVM.TStep.not_actNoReturn_of_not_owesReturn`, {name}`FVM.TStep.not_actNoReturn_of_returns`,
  {name}`FVM.TStep.not_actNoReturn_of_halts`.
- Two event steps that agree ({name}`FVM.TStep.AgreeOn`): the predicates of this module transfer
  from a state of the set they agree on, {name}`FVM.TStep.AgreeOn.silentAbove`,
  {name}`FVM.TStep.AgreeOn.divAbove`, {name}`FVM.TStep.AgreeOn.starAbove`,
  {name}`FVM.TStep.AgreeOn.excused`, {name}`FVM.TStep.AgreeOn.actSilentDivAt`,
  {name}`FVM.TStep.AgreeOn.actSilentDiv`, {name}`FVM.TStep.AgreeOn.noReturn` and
  {name}`FVM.TStep.AgreeOn.actNoReturn`.
- The per-activation rule: {name}`FVM.TStep.ActivationPremises`, its five premises
  ({ref "trace-layer-the-per-activation-rule"}[The per-activation rule]);
  {name}`FVM.TStep.activation_ok`, the rule, with a measure in any well-founded relation, and
  {name}`FVM.TStep.activation_ok_nat`, with a measure in `Nat`; the steps of its proof,
  {name}`FVM.TStep.stay_or_exit`, {name}`FVM.TStep.frameOK_compose`, {name}`FVM.TStep.own_or_callee`
  and {name}`FVM.TStep.own_inv`; and {name}`FVM.TStep.Star.starAbove`, a finite sequence along which
  an invariant keeps the depth at `k` or more is a stretch above `k`.
- The three ways to discharge the call premise: {name}`FVM.TStep.callee_exempt`, the callee is
  exempt; {name}`FVM.TStep.callee_not_silentAbove`, the callee is never silent forever above its
  depth, from its progress ({name}`FVM.TStep.MakesProgress.not_silentAbove`) or, when no activation
  is exempt, from the rule applied to it ({name}`FVM.TStep.not_silentAbove_of_frameOK_no_exempt`);
  and {name}`FVM.TStep.callee_frameOK_transitive`, the callee is excused, under the transitive
  reading.
- Silent cycles: {name}`FVM.TStep.silentNext`, {name}`FVM.TStep.silentAbove?`,
  {name}`FVM.TStep.silentAbove_of_cycle`, {name}`FVM.TStep.silentForever_of_cycle`,
  {name}`FVM.TStep.not_excused_of_cycle`, {name}`FVM.TStep.actSilentDiv_of_cycle`; the search
  {name}`FVM.TStep.brent`,
  {name}`FVM.TStep.cycleOK`, {name}`FVM.TStep.detect`, and {name}`FVM.TStep.detect_sound`.

Tests: `FVM.Tests.Core.Trace.StepActivation` reads small event steps with depths, one activation at
a time: an activation excused by an exempt callee that never returns, two that diverge silently and
that the search finds, a chain of calls on which the two readings differ, and loops
that the per-activation rule proves free of silent divergence, one with a lexicographic measure.
It also checks returns, and carries a silent divergence and a failure to return to a step that
agrees with the first where they occur.

{docstring FVM.Excuse}

{docstring FVM.TStep.MakesProgress}

{docstring FVM.TStep.SilentAbove}

{docstring FVM.TStep.Excused}

{docstring FVM.TStep.ActSilentDivAt}

{docstring FVM.TStep.ActSilentDiv}

{docstring FVM.TStep.NoReturn}

{docstring FVM.TStep.ActNoReturn}

{docstring FVM.TStep.Returns}

{docstring FVM.TStep.UpByOne}

{docstring FVM.TStep.ActSilentDiv.reachesSilentDiv}

{docstring FVM.TStep.ActivationPremises}

{docstring FVM.TStep.activation_ok}

{docstring FVM.TStep.callee_exempt}

{docstring FVM.TStep.callee_not_silentAbove}

{docstring FVM.TStep.callee_frameOK_transitive}

{docstring FVM.TStep.actSilentDiv_of_cycle}

{docstring FVM.TStep.detect}

{docstring FVM.TStep.detect_sound}

{docstring FVM.TStep.AgreeOn.actSilentDiv}

{docstring FVM.TStep.AgreeOn.actNoReturn}

## `FVM.Core.Trace.StepQuietProgress`
%%%
tag := "trace-layer-fvmtracestepquietprogress"
%%%

Steps that a language counts as progress though they emit nothing, on an event step with a depth
({ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation]).

- Quiet runs: {name}`FVM.TStep.QuietAbove`, with {name}`FVM.TStep.QuietAbove.silentAbove`,
  {name}`FVM.TStep.QuietAbove.here`, {name}`FVM.TStep.quietAbove_bot_iff`,
  {name}`FVM.TStep.QuietAbove.anti`, {name}`FVM.TStep.QuietAbove.mono` and
  {name}`FVM.TStep.QuietAbove.star`.
- Quiet divergence of an activation: {name}`FVM.TStep.ActQuietDivAt`,
  {name}`FVM.TStep.ActQuietDiv`; {name}`FVM.TStep.actQuietDiv_iff_at`,
  {name}`FVM.TStep.ActQuietDivAt.actSilentDivAt`, {name}`FVM.TStep.ActQuietDiv.actSilentDiv`,
  {name}`FVM.TStep.actQuietDiv_bot_iff`, {name}`FVM.TStep.ActQuietDivAt.anti`,
  {name}`FVM.TStep.ActQuietDiv.anti`, {name}`FVM.TStep.ActQuietDiv.of_transitive` and
  {name}`FVM.TStep.not_actQuietDiv_of_not_owes`.
- Requirements on a region: {name}`FVM.TStep.QuietIn`, with {name}`FVM.TStep.QuietIn.quietAbove`,
  {name}`FVM.TStep.quietIn_top_iff`, {name}`FVM.TStep.QuietIn.anti` and
  {name}`FVM.TStep.QuietIn.mono_stay`; {name}`FVM.TStep.ActQuietDivInAt`,
  {name}`FVM.TStep.ActQuietDivIn`; {name}`FVM.TStep.ActQuietDivInAt.actQuietDivAt`,
  {name}`FVM.TStep.ActQuietDivIn.actQuietDiv`, {name}`FVM.TStep.ActQuietDivIn.actSilentDiv`,
  {name}`FVM.TStep.actQuietDivIn_top_iff`, {name}`FVM.TStep.ActQuietDivIn.mono_stay`,
  {name}`FVM.TStep.ActQuietDivIn.mono_exempt`, {name}`FVM.TStep.ActQuietDivIn.anti` and
  {name}`FVM.TStep.ActQuietDivIn.of_transitive`.
- Quiet cycles: {name}`FVM.TStep.quietStates`, {name}`FVM.TStep.cycleQuiet`;
  {name}`FVM.TStep.mem_silentStates`, {name}`FVM.TStep.cycle_reach`,
  {name}`FVM.TStep.quietAbove_of_cycle`, {name}`FVM.TStep.actQuietDiv_of_cycle`,
  {name}`FVM.TStep.actQuietDiv_of_cycleOK` and {name}`FVM.TStep.actQuietDivIn_of_cycle`.
- Two event steps that agree: {name}`FVM.TStep.AgreeOn.quietAbove`,
  {name}`FVM.TStep.AgreeOn.actQuietDivAt`, {name}`FVM.TStep.AgreeOn.actQuietDiv`,
  {name}`FVM.TStep.AgreeOn.quietIn` and {name}`FVM.TStep.AgreeOn.actQuietDivIn`.

Tests: `FVM.Tests.Core.Trace.StepQuietProgress` reads a silent cycle in an activation that owes
progress under two sets of steps that count: with none, the search, its check and the quiet check
find a quiet divergence; with one step of the cycle counting, no run is quiet, so the two sets
disagree. With the requirement on a region that every run leaves, no activation diverges quietly in
it, though the cycle is a quiet divergence when the requirement binds the whole activation.

{docstring FVM.TStep.QuietAbove}

{docstring FVM.TStep.ActQuietDivAt}

{docstring FVM.TStep.ActQuietDiv}

{docstring FVM.TStep.ActQuietDiv.actSilentDiv}

{docstring FVM.TStep.ActQuietDiv.anti}

{docstring FVM.TStep.QuietIn}

{docstring FVM.TStep.ActQuietDivIn}

{docstring FVM.TStep.actQuietDivIn_top_iff}

{docstring FVM.TStep.cycleQuiet}

{docstring FVM.TStep.actQuietDiv_of_cycleOK}

## `FVM.Core.Trace.StepTermination`
%%%
tag := "trace-layer-fvmtracesteptermination"
%%%

Terminating step sequences, the measure rule for termination, and the check
({ref "trace-layer-terminating-step-sequences"}[Terminating step sequences]).

- {name}`FVM.TStep.Terminates`; {name}`FVM.TStep.Halts.result_eq`,
  {name}`FVM.TStep.Terminates.not_bad`.
- Along the run: {name}`FVM.TStep.Terminates.of_star`, {name}`FVM.TStep.Terminates.of_step`,
  {name}`FVM.TStep.Terminates.step`, {name}`FVM.TStep.Terminates.star`,
  {name}`FVM.TStep.terminates_of_ret`, {name}`FVM.TStep.Terminates.mono`.
- Termination and divergence: {name}`FVM.TStep.terminates_iff`,
  {name}`FVM.TStep.Terminates.not_diverges`, {name}`FVM.TStep.SilentForever.diverges`,
  {name}`FVM.TStep.Terminates.not_reachesSilentDiv`, {name}`FVM.TStep.Terminates.not_actSilentDiv`,
  {name}`FVM.TStep.Terminates.not_actNoReturn`.
- The measure rule: {name}`FVM.TStep.terminates_of_measure_wf`,
  {name}`FVM.TStep.terminates_of_measure`.
- The check: {name}`FVM.TStep.haltsWithin`, {name}`FVM.TStep.after`, {name}`FVM.TStep.states`,
  {name}`FVM.TStep.Verdict`, {name}`FVM.TStep.lassoOK`, {name}`FVM.TStep.firstRepeat`,
  {name}`FVM.TStep.findLasso`, {name}`FVM.TStep.check`; {name}`FVM.TStep.halts_of_haltsWithin`,
  {name}`FVM.TStep.star_of_after`, {name}`FVM.TStep.diverges_of_lassoOK`,
  {name}`FVM.TStep.lassoOK_of_findLasso`, {name}`FVM.TStep.check_halts`,
  {name}`FVM.TStep.check_lasso`, {name}`FVM.TStep.terminates_of_check`,
  {name}`FVM.TStep.not_terminates_of_check_bad`, {name}`FVM.TStep.not_terminates_of_check_lasso`.

Tests: `FVM.Tests.Core.Trace.StepTermination`: a countdown and a two-phase loop terminate by the
measure rule, the second at the lexicographic order; a countdown that ends with a bad result from
an odd start, which the check refutes; a server and a spin, in which the check finds a lasso, and a
run whose lasso has a stem; and the check's verdict {name FVM.TStep.Verdict.unknown}`unknown` when
the fuel is short.

{docstring FVM.TStep.Terminates}

{docstring FVM.TStep.terminates_iff}

{docstring FVM.TStep.Terminates.not_actNoReturn}

{docstring FVM.TStep.terminates_of_measure_wf}

{docstring FVM.TStep.Verdict}

{docstring FVM.TStep.check}

{docstring FVM.TStep.diverges_of_lassoOK}

{docstring FVM.TStep.check_halts}

{docstring FVM.TStep.check_lasso}

## `FVM.Core.Trace.StepSafety`
%%%
tag := "trace-layer-fvmtracestepsafety"
%%%

Safe step sequences, the invariant rule and the search for a counterexample
({ref "trace-layer-safe-step-sequences"}[Safe step sequences]).

- {name}`FVM.TStep.Always`; the invariant rule {name}`FVM.TStep.Always.of_inv`, exact by
  {name}`FVM.TStep.always_iff_inv`.
- Along the run: {name}`FVM.TStep.Always.star`, {name}`FVM.TStep.Always.mono`,
  {name}`FVM.TStep.always_and`, {name}`FVM.TStep.always_end_iff`,
  {name}`FVM.TStep.not_always_of_star`.
- The search: {name}`FVM.TStep.ReachVerdict`, {name}`FVM.TStep.ReachVerdict.prepend`,
  {name}`FVM.TStep.findReach`; {name}`FVM.TStep.findReach_hit`,
  {name}`FVM.TStep.findReach_clear`, {name}`FVM.TStep.halts_of_findReach_clear`,
  {name}`FVM.TStep.always_of_findReach`, {name}`FVM.TStep.not_always_of_findReach`,
  {name}`FVM.TStep.findReach_mono`, {name}`FVM.TStep.findReach_hit_iff`,
  {name}`FVM.TStep.findReach_clear_iff`.

Tests: `FVM.Tests.Core.Trace.StepSafety`: a count that halts, safe by the invariant rule and for its
ends, whose search hits, is clear with its end or runs out of fuel; a ring that never halts, safe by
the invariant rule though its search is never clear, whose hit refutes a smaller bound; a count
whose step from one state faults, found by a test that reads the step; and the search's exactness,
the first hit before a later one, more fuel, and the invariant rule's exactness on the count.

{docstring FVM.TStep.Always}

{docstring FVM.TStep.Always.of_inv}

{docstring FVM.TStep.always_iff_inv}

{docstring FVM.TStep.ReachVerdict}

{docstring FVM.TStep.findReach}

{docstring FVM.TStep.findReach_hit_iff}

{docstring FVM.TStep.findReach_clear_iff}

## `FVM.Core.Trace.Classify`
%%%
tag := "trace-layer-fvmtraceclassify"
%%%

Traces without gaps, the three kinds of run, and the run of an event step
({ref "trace-layer-classifying-runs"}[Classifying runs],
{ref "trace-layer-a-step-sequence-and-its-run"}[A step sequence and its run]).

- {name}`FVM.Str.GapFree`, with {name}`FVM.Str.gapFree_ofList`,
  {name}`FVM.Str.GapFree.prepend`, {name}`FVM.Str.GapFree.known_lt`, {name}`FVM.Str.adm_gapFree`
  and {name}`FVM.Str.GapFree.cases`; {name}`FVM.Str.prepend_eq_ofList`.
- {name}`FVM.T.GapFree`, {name}`FVM.T.iter_gapFree` and {name}`FVM.T.classify`.
- {name}`FVM.TStep.toT` and {name}`FVM.TStep.run`, with {name}`FVM.TStep.run_unfold`,
  {name}`FVM.TStep.run_of_star` and {name}`FVM.TStep.run_gapFree`.
- The step sequence against the value: {name}`FVM.TStep.run_eq_ret_iff`, and so
  {name}`FVM.TStep.halts_unique`, two halting sequences from one state end alike;
  {name}`FVM.TStep.run_eq_bot_iff`, {name}`FVM.TStep.emitsIndex_of_events`,
  {name}`FVM.TStep.reachesSilentDiv_iff_finite` and {name}`FVM.TStep.classify`.
- {name}`FVM.TStep.not_reachesSilentDiv_iff_wp`, {name}`FVM.TStep.wp_eventful_of_measure`,
  {name}`FVM.TStep.EventfulPost` and {name}`FVM.TStep.wp_eventful_of_measure_vc`.
- Two event steps that agree: {name}`FVM.TStep.AgreeOn.run_eq`, the same run; and
  {name}`FVM.TStep.run_eq_or_stops`, a step that agrees with another except where it stops.

Tests: `FVM.Tests.Core.Trace.Classify` reads the runs of the steps of `FVM.Tests.Core.Trace.Step` in
the trace base, one of each kind, and proves the absence of silent divergence with a measure that
emitting steps raise, where `vcgen` reduces each per-step triple to one verification condition. It
also reads an earlier index off a known one in a trace without gaps. The two counting loops of the
step tests have the same run where they agree, and the checked one stops after a prefix of the
other's events.

{docstring FVM.Str.GapFree}

{docstring FVM.T.iter_gapFree}

{docstring FVM.T.classify}

{docstring FVM.TStep.run}

{docstring FVM.TStep.emitsIndex_of_events}

{docstring FVM.TStep.reachesSilentDiv_iff_finite}

{docstring FVM.TStep.classify}

{docstring FVM.TStep.not_reachesSilentDiv_iff_wp}

{docstring FVM.TStep.wp_eventful_of_measure_vc}

{docstring FVM.TStep.run_eq_or_stops}

## `FVM.Core.Trace.Map`
%%%
tag := "bases-fvmtracemap"
%%%

Mapping the events of a run. {name}`FVM.T.mapEv` `f` maps every event of a run of the trace base
and keeps its shape: a run that halted stays halted, with its list mapped and the same value, and a
divergence stays a divergence, with its stream mapped by {name}`FVM.Str.map`. It is an iteration
morphism ({name}`FVM.T.mapEv_iterMorph`;
{ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop]), so it
commutes with loops: the run of a loop whose events are renamed or tagged is the run of the loop,
mapped. The pool tags each thread's events with its id so
({ref "pool-layer-a-pool-of-one-thread"}[A pool of one thread]).

Filtering the events of a stream. {name}`FVM.Str.filterMap` `f` keeps the events that `f` maps to
`some`, and maps them; it reads, for instance, the events of one thread off an interleaved trace.
On a partial stream the image cannot be computed index by index: its `k`-th event depends on how
many earlier events pass, which is known only once every earlier index is. So the image is the
limit of the images of the stream's _known prefixes_, its first `n` events when all of them are
known ({name}`FVM.Str.take?`). That limit is continuous ({name}`FVM.Str.filterMap_csup`), so what
is read off the filtered trace of a loop's run is read off the runs that approximate it, and it
never has a gap ({name}`FVM.Str.filterMap_gapFree`), whatever the stream: the filter stops at the
first unknown index, where {name}`FVM.Str.map` keeps what follows it.

- {name}`FVM.Str.map`, with {name}`FVM.Str.map_apply` and {name}`FVM.Str.map_prepend`.
- {name}`FVM.T.mapEv`, with {name}`FVM.T.mapEv_prepend` and {name}`FVM.T.mapEv_iterMorph`.
- Known prefixes: {name}`FVM.Str.take?`, with {name}`FVM.Str.take?_succ`,
  {name}`FVM.Str.take?_length`, {name}`FVM.Str.take?_get`, {name}`FVM.Str.take?_of_known`,
  {name}`FVM.Str.take?_add`, {name}`FVM.Str.take?_le`, {name}`FVM.Str.take?_csup`,
  {name}`FVM.Str.mem_take?`, {name}`FVM.Str.take?_ofList_prefix` and
  {name}`FVM.Str.take?_ofList_full`.
- The filter: {name}`FVM.Str.prefixImages`, {name}`FVM.Str.chain_prefixImages`,
  {name}`FVM.Str.filterMap` and {name}`FVM.Str.filterMap_apply`; {name}`FVM.Str.filterMap_mono`,
  {name}`FVM.Str.chain_filterMap` and {name}`FVM.Str.filterMap_csup`;
  {name}`FVM.Str.filterMap_gapFree`; {name}`FVM.Str.filterMap_of_total`, the map on a stream
  without gaps whose events all pass, {name}`FVM.Str.filterMap_of_none` and
  {name}`FVM.Str.filterMap_ofList`.

Tests: `FVM.Tests.Core.Trace.Map` maps the events of concrete streams and runs, halted and
diverging, and of the run of a loop, which is the loop with its events mapped. It computes known
prefixes, and filters a finite trace, a stream without gaps through a total map, and a stream with a
gap, where the map keeps what follows the gap and the filter stops at it.

{docstring FVM.T.mapEv}

{docstring FVM.T.mapEv_iterMorph}

{docstring FVM.Str.take?}

{docstring FVM.Str.filterMap}

{docstring FVM.Str.filterMap_apply}

{docstring FVM.Str.filterMap_csup}

{docstring FVM.Str.filterMap_gapFree}

{docstring FVM.Str.filterMap_of_total}

## `FVM.Core.Trace.Activation`
%%%
tag := "trace-layer-fvmtraceactivation"
%%%

A silent divergence of an activation, read off the run's value
({ref "trace-layer-silent-divergence-of-an-activation"}[Silent divergence of an activation]).

- {name}`FVM.TStep.run_eq_of_silentAbove` and {name}`FVM.TStep.ActSilentDiv.run_div`.

Tests: `FVM.Tests.Core.Trace.Activation` reads the value of a run in which an activation that owes
progress emits once and is then silent forever, and shows two states whose runs have the same
value while only one has a silent divergence of an activation.

{docstring FVM.TStep.run_eq_of_silentAbove}

{docstring FVM.TStep.ActSilentDiv.run_div}

## `FVM.Core.Trace.Stack`
%%%
tag := "trace-layer-fvmtracestack"
%%%

The monad {name}`FVM.SemT` and primitives that never diverge
({ref "trace-layer-the-monad-semt"}[The monad `SemT`],
{ref "trace-layer-loop-free-primitives"}[Loop-free primitives]).

- {name}`FVM.SemT` `ε σ E`: an `abbrev` for `SemB ε σ (T E)`.
- {name}`FVM.SemT.wp_eq_run`, {name}`FVM.SemT.wp_eq` and {name}`FVM.SemT.triple_iff`.
- {name}`FVM.SemT.emit`, with {name}`FVM.SemT.run_emit` and {name}`FVM.SemT.emit_spec`;
  {name}`FVM.SemT.stuck_spec`, the `vcgen` specification of {name FVM.Stuck.stuck}`stuck`, which
  ends an unrolling out of fuel, as a bounded check runs one: for every divergence postcondition,
  its verification condition is the divergence postcondition on the history so far.
- {name}`FVM.SemT.NoDiv` and {name}`FVM.FrameSem.PrimsNoDiv`.

Tests: `FVM.Tests.Core.Trace.Stack` runs programs that emit, change the state and throw, checks the
weakest precondition on them, uses `vcgen` with {name}`FVM.SemT.emit_spec`, and proves that the
primitives of a frame semantics never diverge.

{docstring FVM.SemT}

{docstring FVM.SemT.wp_eq}

{docstring FVM.SemT.emit_spec}

{docstring FVM.SemT.stuck_spec}

{docstring FVM.SemT.NoDiv}

{docstring FVM.FrameSem.PrimsNoDiv}

## `FVM.Core.Trace.Adequacy`
%%%
tag := "trace-layer-fvmtraceadequacy"
%%%

The machine over the trace base as the run of an event step
({ref "trace-layer-adequacy-of-the-machine"}[Adequacy of the machine]).

- {name}`FVM.StepNoDiv` and {name}`FVM.toTStep`, with {name}`FVM.toTStep_run`;
  {name}`FVM.TStep.run_div_iff`.
- Halts with no {name}`FVM.StepNoDiv`: {name}`FVM.iter_eq_ret_iff_halts`, from
  {name}`FVM.iter_of_halts_toTStep` and {name}`FVM.halts_toTStep_of_iter`.
- Primitives that never diverge: {name}`FVM.SemT.noDiv_pure`, {name}`FVM.SemT.noDiv_throw`,
  {name}`FVM.SemT.noDiv_emit`, {name}`FVM.SemT.noDiv_bind`, {name}`FVM.SemT.noDiv_map`,
  {name}`FVM.SemT.noDiv_of_triple` and {name}`FVM.FrameSem.primsNoDiv_of_triples`.
- {name}`FVM.SemT.mstep_noDiv`, {name}`FVM.SemT.stepNoDiv_mstep` and {name}`FVM.SemT.machineStep`;
  {name}`FVM.SemT.runM_run_eq` and {name}`FVM.SemT.callBig_run_eq`.
- On the machine and the big step: {name}`FVM.SemT.runM_classify`,
  {name}`FVM.SemT.callBig_classify`, {name}`FVM.SemT.runM_div_iff`,
  {name}`FVM.SemT.callBig_div_iff`, {name}`FVM.SemT.callBig_ret_iff`,
  {name}`FVM.SemT.callBig_reachesSilentDiv_iff_finite`, {name}`FVM.SemT.wp_true_iff`,
  {name}`FVM.SemT.callBig_not_reachesSilentDiv_iff_wp` and
  {name}`FVM.SemT.callBig_not_reachesSilentDiv_of_total`;
  {name}`FVM.SemT.callBig_halts_of_wp_total`, a total-correctness `wp` on the big step makes its
  step sequence halt, with an outcome that the outcome postcondition accepts, if any.
- {name}`FVM.SemT.GapFree` and {name}`FVM.SemT.iter_gapFree`.
- A machine step from its primitive's run: {name}`FVM.SemT.machineStep_eq_of_run`,
  {name}`FVM.SemT.machineStep_exec_eq`; and its depth: {name}`FVM.SemT.machineStep_depth`,
  {name}`FVM.SemT.machineStep_upByOne`.

Tests: `FVM.Tests.Core.Trace.Adequacy` checks by evaluation that the big step and the run of the
machine's event step agree, relates the machine to them by {name}`FVM.SemT.runM_run_eq`, proves
that the primitives of a frame semantics never diverge, classifies calls, reads a halting step
sequence off a total `wp`, and shows that {name}`FVM.FrameSem.PrimsNoDiv` cannot be left out. It
also reads the fixpoint of a countdown off its event step's halt, and shows that from a step that
diverges neither the fixpoint nor the event step halts.

{docstring FVM.StepNoDiv}

{docstring FVM.toTStep}

{docstring FVM.iter_eq_ret_iff_halts}

{docstring FVM.FrameSem.primsNoDiv_of_triples}

{docstring FVM.SemT.machineStep}

{docstring FVM.SemT.runM_run_eq}

{docstring FVM.SemT.callBig_classify}

{docstring FVM.SemT.callBig_div_iff}

{docstring FVM.SemT.callBig_not_reachesSilentDiv_iff_wp}

{docstring FVM.SemT.callBig_halts_of_wp_total}

{docstring FVM.SemT.machineStep_eq_of_run}

{docstring FVM.SemT.machineStep_upByOne}

## `FVM.Core.Trace.Exec`
%%%
tag := "trace-layer-fvmtraceexec"
%%%

The executable driver ({ref "trace-layer-an-executable-driver"}[An executable driver]).

- {name}`FVM.Exec.Halt`, {name}`FVM.Exec.loop`; {name}`FVM.Exec.loop_done`,
  {name}`FVM.Exec.loop_outOfFuel`.

The summary is taken before the step and handed to the observer after it. An observer that read
the state the step started from, once the step has run, would make compiled code keep that state
alive while the step runs. A step that updates a part of the state, such as an array, would then
find that part shared and copy it.

When the summary, such as the state's size, keeps no part of the state, the step holds the only
reference to it and may update it in place. An observer that needs the whole state takes the
identity as its summary, and keeps the state alive across the step. No theorem states the compiled
order: the driver binds the summary before it matches on the step's result. The tests check that
order as Lean's interpreter runs the driver, and a client that relies on it in natively compiled
code checks it by measurement.

Tests: `FVM.Tests.Core.Trace.Exec` runs the driver on a counting step, within its fuel and out of
it, and on a diverging step, with an observer that counts the steps and one that records the
summaries it sees; checks that a summary read through the identity gives the same ends at fuels 0
to 5; applies both theorems to the counting step; and checks the compiled order: a step that writes
an array of its state writes it in place at every step under a summary that keeps no part of the
state, and copies it at every step under the identity.

{docstring FVM.Exec.Halt}

{docstring FVM.Exec.loop}

{docstring FVM.Exec.loop_done}

{docstring FVM.Exec.loop_outOfFuel}

## Using the trace layer
%%%
tag := "trace-layer-using-the-trace-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * an event step
  * the three kinds of run, on its step sequence and on its value
  * {name}`FVM.TStep.classify`
*
  * an event step and a measure that decreases on silent steps
  * no silent divergence, as a weakest precondition
  * {name}`FVM.TStep.wp_eventful_of_measure_vc`; once {name}`FVM.TStep.toT` is unfolded, `vcgen`
    reduces each per-step triple to one verification condition
*
  * a depth, a step that pushes at most one frame, progress requirements, and the premises for
    every activation that owes progress
  * no silent divergence of any activation
  * {name}`FVM.TStep.activation_ok`, then {name}`FVM.TStep.not_actSilentDiv_iff`
*
  * an event step with a depth and decidable states, and a reachable state
  * a silent divergence of an activation, when the search finds a silent cycle
  * {name}`FVM.TStep.detect`, {name}`FVM.TStep.detect_sound`
*
  * an event step, an invariant kept by every step that continues, a measure that decreases on
    each of them in a well-founded order, and no step from the invariant that halts with a bad
    result
  * termination from every state of the invariant
  * {name}`FVM.TStep.terminates_of_measure_wf`, {name}`FVM.TStep.terminates_of_measure`
*
  * an event step with decidable states, and fuel
  * a proof of termination when the run halts with a result that is not bad, a refutation by a bad
    result or a lasso, or {name FVM.TStep.Verdict.unknown}`unknown`
  * {name}`FVM.TStep.check`, {name}`FVM.TStep.terminates_of_check`,
    {name}`FVM.TStep.not_terminates_of_check_bad`, {name}`FVM.TStep.not_terminates_of_check_lasso`
*
  * an event step, and a property that every state the run reaches must meet
  * safety from an invariant kept by every step that continues, or a hit that refutes it and a clear
    verdict that proves it for a run that halts within the fuel
  * {name}`FVM.TStep.Always.of_inv`; {name}`FVM.TStep.findReach`,
    {name}`FVM.TStep.not_always_of_findReach`, {name}`FVM.TStep.always_of_findReach`
*
  * a depth, return requirements and `bad`, and a proof that each live activation that owes a
    return returns, or a run that halts with a result that `bad` does not pick
  * no activation that owes a return fails to return
  * {name}`FVM.TStep.not_actNoReturn_of_returns`, {name}`FVM.TStep.not_actNoReturn_of_halts`
*
  * a frame semantics over {name}`FVM.SemT`, with a total triple from every state per primitive
  * the machine and the big step as the run of an event step
  * {name}`FVM.FrameSem.primsNoDiv_of_triples`, then {name}`FVM.SemT.runM_run_eq`,
    {name}`FVM.SemT.callBig_run_eq`, {name}`FVM.SemT.callBig_classify`
*
  * two event steps, and a set of states where they agree, or one that agrees with the other
    except where it stops
  * the same run; or the same run, or a stop after a prefix of the other's events
  * {name}`FVM.TStep.AgreeOn.run_eq`, {name}`FVM.TStep.run_eq_or_stops`; for a budget,
    {ref "effects-layer-budgets-at-every-oracle"}[Budgets at every oracle]
*
  * a step of the trace base and fuel, for an interpreter
  * a run that does not grow the call stack, with its three ends; when it finishes, the loop's run
  * {name}`FVM.Exec.loop`, {name}`FVM.Exec.loop_done`, {name}`FVM.Exec.loop_outOfFuel`
:::
