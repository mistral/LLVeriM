import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The program-logic layer" =>
%%%
tag := "logic-layer"
%%%

A program's loops, control-flow graphs and recursive functions are least fixpoints
({ref "base-layer"}[The base layer]), and a proof cannot unfold a least fixpoint to the end: a run
may go round forever. The program-logic layer proves a triple about such a program from triples
about one round of it, one step of a loop, one block of a graph, one body of a function, with
rules of two kinds: fixpoint induction for partial correctness, and induction on a measure for
total correctness. It states each rule once, for every monad with the type classes it needs, and
gives the loop and graph rules a form for the tactic `vcgen`, which then reduces a whole loop or
graph, and a call through its contract, to plain goals: one for each way out of a step, plus a few
side conditions. The layer also gives
control-flow graphs their form: the block monad {name}`FVM.BM`, whose exceptions are jumps, and
{name}`FVM.runBM`, which runs a graph as one loop.

- {ref "background-the-program-logic-in-general"}[The program logic in general]: triples, weakest
  preconditions, `vcgen`, and partial against total correctness, as Lean's library `Std.WP` gives
  them.
- {ref "logic-layer-why-stdwp-and-vcgen"}[Why `Std.WP` and `vcgen`]: why FVM builds on Lean's
  logic, and what this layer adds to it.
- {ref "logic-layer-admissible-triples"}[Admissible triples]: the type class that lets fixpoint
  induction prove a partial triple.
- {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`],
  {ref "logic-layer-the-rules-in-vcgen"}[The rules in `vcgen`],
  {ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions] and
  {ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]: the rules
  for loops, graphs and recursive functions.
- {ref "logic-layer-well-founded-measures"}[Well-founded measures]: total rules whose measure
  decreases in any order without infinite descent, such as pairs compared lexicographically.
- {ref "logic-layer-specifications-read-off-an-equation"}[Specifications read off an equation] and
  {ref "logic-layer-reading-a-triple-back"}[Reading a triple back]: triples of the language's own
  commands into the logic, and statements about runs out of it.

The chapter assumes triples of a precondition and a postcondition, and its first part recalls the
form that Lean gives them. Each example applies a rule to arbitrary parameters, declared with
`variable`, and the {ref "logic-layer-reference"}[reference] lists every module with its
declarations.

```lean -show
namespace Logic
```

```lean
open Lean.Order Std.WP FVM

set_option experimental.vcgen true
```

# The program logic in general
%%%
tag := "background-the-program-logic-in-general"
%%%

FVM's program logic is that of Lean's library `Std.WP`. This part recalls what the rest of the
chapter builds on: triples, their exception postconditions, the tactic `vcgen`, and the two
readings of a triple about a program that may run forever.

## Triples and weakest preconditions
%%%
tag := "background-triples-and-weakest-preconditions"
%%%

An instance `WPMonad m Pred EPred` of the type class {name}`WPMonad` fixes two types:

- `Pred`, the type of _assertions_, for preconditions, and for postconditions once applied to a
  result;
- `EPred`, the type of _exception postconditions_: what must hold when a run does not return a
  value.

Both types are instances of {name}`Assertion`: a _complete lattice_, ordered by entailment
`P ⊑ Q`, in which every set of elements has a least upper bound and a greatest lower bound. Lean
writes this order with the symbol of the order of definedness, `⊑`, and the least element, which
holds nowhere, with the symbol of the bottom, `⊥`. The type of the operands tells which is meant:
entailment between assertions, or definedness between computations.

For a program `x`, a postcondition `Q` and an exception postcondition `E`, the _weakest
precondition_ `wp x Q E` ({name Std.WP.WP.wp}`wp`) is the assertion under which a run of `x`
either returns a value that meets `Q`, or returns no value and meets `E`. A triple
`⦃ P ⦄ x ⦃ Q; E ⦄` with the precondition `P`, the structure {name}`Triple`, says
`P ⊑ wp x Q E`. The examples of this chapter range over a monad `m` with {name}`LawfulMonad`,
Lean's two order type classes ({ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a
monad]) and such an instance:

```lean
variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]
  {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
  {α β σ ε ρ S R C : Type}

example (x : m α) (P : Pred) (Q : α → Pred) (E : EPred) :
    ⦃ P ⦄ x ⦃ Q; E ⦄ ↔ P ⊑ wp x Q E :=
  Triple.iff
```

Each transformer changes `Pred` or `EPred` in one way. {name}`StateT` adds a state argument to
`Pred`, and passes the final state to the postcondition. {name}`ReaderT` adds an argument,
the reader value. {name}`ExceptT` adds a component to `EPred`
({ref "background-exception-postconditions"}[Exception postconditions]).

```lean
example (x : StateT σ m α) (Q : α → σ → Pred) (E : EPred) (s : σ) :
    wp x Q E s = wp (x.run s) (fun (a, s') => Q a s') E := rfl

example (x : ReaderT ρ m α) (Q : α → ρ → Pred) (E : EPred) (r : ρ) :
    wp x Q E r = wp (x.run r) (fun a => Q a r) E := rfl
```

Assertions are ordered argument by argument, so a triple over `ReaderT ρ m` holds at every reader
value. The effects layer relies on this
({ref "effects-layer-why-the-oracle-is-a-reader"}[Why the oracles are in a reader]).

The _meet_ of the lattice, `P ⊓ Q`, is "`P` and `Q`". For a proposition `p`, `⌜p⌝` turns `p` into
an assertion: the greatest one if `p` holds, and the least one otherwise. Both appear in FVM's
rules and in the goals that the tactic `vcgen` leaves
({ref "background-generating-verification-conditions"}[Generating verification conditions]):

```lean
example (p : Prop) (I : σ → Prop) (s : σ) : (⌜p⌝ ⊓ I) s = (p ∧ I s) := by
  simp
```

## Exception postconditions
%%%
tag := "background-exception-postconditions"
%%%

An exception postcondition has one component per way that a run can end without a value. On a
monad built from transformers, that is one component per {name}`ExceptT`, outermost first, then a
last component for the base, the innermost monad, inside all the transformers
({ref "bases-what-a-base-is"}[What a base is]). The component of an {name}`ExceptT` is read at the
thrown value, and at the state of the throw if a {name}`StateT` lies inside it. A language throws
its outcomes this way
({ref "background-why-divergence-is-the-bottom"}[Why divergence is not an outcome]).

```lean
example (e : ε) (Q : α → Pred) (E : (ε → Pred) × EPred) :
    ⦃ E.1 e ⦄ (throw e : ExceptT ε m α) ⦃ Q; E ⦄ := by
  vcgen
```

The base's component is read on the runs that the base ends without a value. Over {name}`Option`
those are the runs that give {name Option.none}`none`, the divergences, so the base's component is
the _divergence postcondition_:

```lean
example (Q : α → Prop) (E : Unit → Prop) : wp (none : Option α) Q E = E () := rfl
```

Over the trace base, which keeps the events of a run in its value
({ref "bases-the-trace-base-t"}[The trace base `T`]), the base's component is a property of the
whole trace of a run that never
ends ({ref "bases-weakest-preconditions-on-the-trace-base"}[Weakest preconditions on the trace
base]).

The notation `⦃ P ⦄ x ⦃ Q ⦄`, without `; E`, takes the least exception postcondition, whose every
component is false. So it forbids every outcome, and divergence too.

## Generating verification conditions
%%%
tag := "background-generating-verification-conditions"
%%%

The tactic `vcgen` proves a triple by walking the program. It applies the specification of each
operation ({name MonadState.get}`get`, {name MonadStateOf.set}`set`,
{name MonadExcept.throw}`throw`, bind, `if`), and leaves _verification conditions_, plain goals
about the state, for other tactics. At a command of the program's own, it applies a _specification
lemma_: a triple about that command, registered with the attribute `@[spec]` or passed to the
tactic. Given triples of a command `x` and of what follows it, passed as specification lemmas,
`vcgen` proves their composition:

```lean
example (x : m α) (k : α → m β) (P : Pred) (T : α → Pred) (Q : β → Pred) (E : EPred)
    (hx : ⦃ P ⦄ x ⦃ T; E ⦄) (hk : ∀ a, ⦃ T a ⦄ k a ⦃ Q; E ⦄) :
    ⦃ P ⦄ (x >>= k) ⦃ Q; E ⦄ := by
  vcgen [hx, hk]
```

`vcgen` needs `import Std.Tactic.Do`, and is experimental: it warns at each call unless the option
`experimental.vcgen` is set, as at the start of this chapter. The repository builds with
`lake build --wfail`, where that warning fails the build ({ref "maintaining-pitfalls"}[Pitfalls]).

Here it proves a block, over any base whose assertions are propositions. The block reads the state
`s`, then writes `f s` if `c s` holds, and throws `e` otherwise. `vcgen` leaves one condition per
branch, which are the hypotheses `h₁` and `h₂`:

```lean
example {EP : Type} [Assertion EP] [WPMonad m Prop EP] (c : σ → Prop) [DecidablePred c]
    (f : σ → σ) (e : ε) (P : σ → Prop) (Q : Unit → σ → Prop) (O : ε → σ → Prop) (D : EP)
    (h₁ : ∀ s, P s → c s → Q () (f s)) (h₂ : ∀ s, P s → ¬ c s → O e s) :
    ⦃ P ⦄ (do let s ← get; if c s then set (f s) else throw e : ExceptT ε (StateT σ m) Unit)
    ⦃ Q; (O, D) ⦄ := by
  vcgen
  · exact h₁ _ ‹_› ‹_›
  · exact h₂ _ ‹_› ‹_›
```

The base's component `D` is not constrained: the block has no loop, so every run returns or
throws. For loops, this layer gives `vcgen` the rules it needs
({ref "logic-layer-the-rules-in-vcgen"}[The rules in `vcgen`]).

## Partial and total correctness
%%%
tag := "background-partial-and-total-correctness"
%%%

What a triple promises about a run that never ends lies in its divergence postcondition. The
divergence postcondition `fun _ => True` accepts divergence: the triple promises `Q` only of the
runs that return, which is _partial correctness_. The divergence postcondition `fun _ => False`
rejects it: the triple also promises that every run ends, which is _total correctness_.

Partial correctness of a loop is proved by
{ref "background-fixpoint-induction"}[fixpoint induction], so a partial triple must be
admissible in its program: a property that the supremum of a chain keeps, and that the bottom has.
This layer gives a side condition on the precondition and the exception postcondition, `divOK`,
under which it is ({ref "logic-layer-admissible-triples"}[Admissible triples]).

A total triple is not admissible as soon as its precondition holds somewhere. An admissible
property holds of `⊥`, and a total triple rejects `⊥`, which diverges from every state. Over
{name}`Option`, where `⊥` is {name Option.none}`none`, the example shows that `⊥` breaks the total
triple with the precondition `True`, so the triple is not admissible:

```lean
example (Q : α → Prop) :
    ¬ admissible (fun x : Option α => ⦃ True ⦄ x ⦃ Q; fun _ => False ⦄) :=
  not_admissible_of_not_bot fun ⟨h⟩ => by
    have := h trivial
    rw [show (⊥ : Option α) = none from PartialOrder.rel_antisymm (bot_le _) FlatOrder.rel.bot]
      at this
    exact this
```

So total correctness is proved by induction on a measure. The unfolding equation, which every
fixpoint satisfies, is enough, so the proof never uses leastness. This layer gives both rules for
loops, graphs and recursive functions. The usual choice in FVM is partial correctness without
outcomes: {name}`False` on outcomes, {name}`True` on divergence. The trace base allows two more
choices, on the events of a run that never ends
({ref "bases-four-divergence-postconditions"}[Four divergence postconditions]).

# Why `Std.WP` and `vcgen`
%%%
tag := "logic-layer-why-stdwp-and-vcgen"
%%%

In FVM the meaning of a program is a computation in its monad, and Lean's logic is built on that
computation directly, not on a syntax of
programs with a calculus proved sound against the meaning one construct at a time. A triple is
then a Lean proposition about the very function that runs, and every rule is a theorem about it,
not an axiom of a second semantics.

Lean provides the {name}`WPMonad` instances for {name}`Option`, {name}`ExceptT`, {name}`StateT`
and {name}`ReaderT`, so a language whose monad is built from these transformers gets the logic
with nothing to prove.

What `Std.WP` lacks is what this layer adds. Its loop rules are about its own loops, and prove
total correctness only. Lean generates a partial-correctness principle for a recursive definition
only when its result type is {name}`Option`, not a transformer over it. And nothing in `Std.WP` is
about control-flow graphs or contracts of recursive functions. The layer proves these rules once,
for every monad with the instances, and gives the loop and graph rules a form for `vcgen`,
registering the partial ones.

*Limits.* The interface of `vcgen`, an experimental tactic, has moved between Lean releases. It
walks the code that follows a branch once per branch;
{ref "logic-layer-jumps-as-exceptions"}[jumps as exceptions] keep this cost from growing with the
size of a function.

# Admissible triples
%%%
tag := "logic-layer-admissible-triples"
%%%

{ref "background-fixpoint-induction"}[Fixpoint induction] proves only admissible properties, and
an admissible property holds of the bottom, a run that never ends from any state. So a triple about
a loop or a recursive function can be proved by fixpoint induction only if the bottom satisfies it.

The bottom satisfies a triple when the triple's
{ref "background-exception-postconditions"}[divergence postcondition] holds wherever the
precondition does. Over {name}`Option`, and every monad built from {name}`ReaderT`,
{name}`ExceptT` and {name}`StateT` over it, a triple that the bottom satisfies is also admissible.
The supremum of a chain over {name}`Option` is one of its elements or the bottom, and the
transformers act pointwise, at each state and reader value.

The type class {name}`FVM.PartialWP` states this fact. In the monad `m`, triples with precondition
`P` and exception postcondition `E` are admissible whenever a side condition `divOK P E` holds.
Instance search computes `divOK` one transformer at a time, from the base outwards:

:::table +header
*
  * monad
  * `divOK P E`
*
  * {name}`Option`
  * `P → E ()`: the divergence postcondition holds where `P` does
*
  * the trace base ({name}`FVM.T`)
  * after each history that `P` allows, the divergence postcondition, read after it, is admissible
    ({ref "bases-admissibility-decides-the-proof-method"}[Admissibility decides the proof
    method])
*
  * `ExceptT ε m`
  * the condition of `m` on `E.2`, the part of `E` that `m` reads; the exception part `E.1` is
    unconstrained
*
  * `StateT σ m`, `ReaderT ρ m`
  * the condition of `m`, at every state or reader value
:::

On `ReaderT ρ (ExceptT ε (StateT σ Option))`, for instance, the side condition says that the
divergence postcondition `E.2` holds wherever `P` does. For partial correctness that component is
`fun _ => True`, and `intros; trivial` closes the condition:

```lean
variable {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK]

example (P : Pred) (Q : α → Pred) (E : EPred) (hE : divOK P E) :
    admissible (fun x : m α => ⦃ P ⦄ x ⦃ Q; E ⦄) :=
  admissible_triple P Q E hE

example {ρ ε σ : Type} :
    PartialWP (ReaderT ρ (ExceptT ε (StateT σ Option))) (ρ → σ → Prop)
      ((ε → σ → Prop) × (Unit → Prop)) (fun P E => ∀ r s, P r s → E.2 ()) :=
  inferInstance

example {ρ ε σ : Type} (P : ρ → σ → Prop) (EO : ε → σ → Prop) :
    ∀ r s, P r s → (EO, fun _ : Unit => True).2 () := by
  intros; trivial
```

A total triple whose precondition holds somewhere is not admissible
({ref "background-partial-and-total-correctness"}[Partial and total correctness]), so the total
rules of the next sections use a measure and the unfolding equation instead, and need no
{name}`FVM.PartialWP`.

*Design.* The type class asks for exactly what fixpoint induction uses. Its side condition relates
`P` to `E`, although over {name}`Option` a condition on `E` alone would do, so that the trace base
({ref "bases-the-trace-base-t"}[The trace base `T`]), which keeps the events of a run that never
ends, has an instance.
There the divergence postcondition reads every event of a diverging run, those emitted before it
started included, which only the precondition describes. So the side condition asks the divergence
postcondition to be admissible in the events that follow each history that `P` allows, not after
every history: after one that breaks a postcondition such as "every event is of an allowed kind",
not even the bottom meets it. The trace base has one instance of its own,
{name}`FVM.T.instPartialWP`, and the rules keep their statements. One instance per transformer
serves every monad built from them, the block monad of
{ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions] included.

*Limits.* FVM provides the instance over {name}`Option` and over the trace base, and the
transformers lift it, to the log base for instance ({ref "bases-what-a-base-is"}[What a base
is]); any other base needs its own. A partial triple
says nothing about termination.

# Floyd rules for `iter`
%%%
tag := "logic-layer-floyd-rules-for-iter"
%%%

A loop `iter step s` ({ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]) is
proved from a _loop invariant_ `I : S → Pred`, an assertion on loop states. The premise is a triple
of one step: from `I s`, the step ends in `I s'` when it returns `.inl s'`, to go round again, and
in the postcondition `Q r` when it returns `.inr r`, to leave. Each way out of the step is an
_edge_: a _back edge_ goes round again, an _exit_ leaves. From that premise, a _Floyd rule_
concludes that the loop, started in `I s`, ends in `Q`.

The partial rule, {name}`FVM.iter_partial`, adds the side condition `divOK` at every invariant
state, and is proved by fixpoint induction. The total rule, {name}`FVM.iter_total`, adds instead a
_measure_ `μ : S → Nat`, a number that decreases on every back edge. The postcondition of a back
edge becomes `⌜μ s' < μ s⌝ ⊓ I s'`: the decrease and the invariant together, in the notation of
{ref "background-triples-and-weakest-preconditions"}[Triples and weakest preconditions]. The total
rule is proved by
induction on the measure, with the unfolding equation, and takes any exception postcondition.

```lean
example (step : S → m (S ⊕ R)) (I : S → Pred) (Q : R → Pred) (E : EPred)
    (hdiv : ∀ s, divOK (I s) E)
    (hstep : ∀ s, ⦃ I s ⦄ step s ⦃ fun | .inl s' => I s' | .inr r => Q r; E ⦄) :
    ∀ s, ⦃ I s ⦄ iter step s ⦃ Q; E ⦄ :=
  iter_partial I hdiv hstep

example (step : S → m (S ⊕ R)) (I : S → Pred) (μ : S → Nat) (Q : R → Pred) (E : EPred)
    (hstep : ∀ s, ⦃ I s ⦄ step s
      ⦃ fun | .inl s' => ⌜μ s' < μ s⌝ ⊓ I s' | .inr r => Q r; E ⦄) :
    ∀ s, ⦃ I s ⦄ iter step s ⦃ Q; E ⦄ :=
  iter_total I μ hstep
```

*Which rule to use.* The partial rule fits the claim that nothing goes wrong: no exception, and
the right result if there is one. It needs no measure, so it fits loops whose termination is
unknown, false, or not worth proving. The total rule fits the claim that the loop returns; it
also holds in a monad without {name}`FVM.PartialWP`. Both take the same invariant, so a measure
turns a partial proof into a total one, provided the step's own triple also holds with the total
exception postcondition: any loop or call inside the step must be proved totally too.

*Design.* Each premise is a triple of one step, so `vcgen` proves it with one condition per edge.
The measure is a {name}`Nat` function of the loop state, so its decrease is a plain inequality.
`Std.WP`'s own loop rules give the measure through an assertion: more general, and heavier to use
when the measure reads the loop state only.
A measure in another order, such as a pair compared lexicographically, takes the rule's
well-founded form ({ref "logic-layer-well-founded-measures"}[Well-founded measures]).

*Limits.* The measure reads the loop state only. A decreasing quantity held in the monad's state
fits when it is copied into the loop state, or fixed at entry as a _ghost parameter_ (a variable of
the theorem that the program does not use) that the invariant relates to the state. A measure over a
state that the loop itself changes is a _ghost measure_: the invariant `Inv s n` is indexed by a
number, and every back edge reaches it at some smaller index, `⨆ n', ⌜n' < n⌝ ⊓ Inv s' n'`, a join
over the indices. The invariant ties the index to the state. {name}`FVM.iter_total_ghost` is that
rule, and the total rule is the same rule with the measure as the index; the memory layer's local
triple uses it beside every assertion ({ref "memory-layer-total-rules"}[Total rules]). A measure
that reads the state, with no index to give, is in {ref "logic-layer-a-measure-in-the-state"}[A
measure in the state].

# The rules in `vcgen`
%%%
tag := "logic-layer-the-rules-in-vcgen"
%%%

Each rule for loops, and for the graphs of the next section, has a second form for `vcgen`, in the
namespace `FVM.Spec`. It states the rule at one start state, and leaves the invariant, and for a
total rule the measure, as _holes_: arguments that `vcgen` does not infer, which the proof gives
after the keyword `invariants`, as `| inv1 => I` and `| inv2 => μ`.

{name}`FVM.Spec.iter_partial` is registered at low priority, so `vcgen` applies it to every loop,
and a proved triple of a particular loop, registered with `@[spec]`, wins over it.
{name}`FVM.Spec.iter_total` is not registered: `vcgen` picks one specification lemma per program,
and the partial rule is the default. A proof passes the total rule by name, as
`vcgen [Spec.iter_total]`.

Take a step that runs a command `x`, then goes round again or leaves, by a test `b` of the
command's result. Given the triple of `x`, `vcgen` leaves four conditions, in this order: the
precondition gives the invariant at the start, the divergence side condition, the back edge, and
the exit. The example takes each condition as a hypothesis, `hP`, `hdiv`, `hback` and `hexit`.
The tactic `solve_by_elim`, which closes a goal by applying hypotheses, then closes each of the four
goals with one of them:

```lean
example (x : S → m α) (b : α → Bool) (f : α → S) (g : α → R)
    (P : Pred) (I : S → Pred) (T : α → Pred) (Q : R → Pred) (E : EPred) (s : S)
    (hx : ∀ s, ⦃ I s ⦄ x s ⦃ T; E ⦄) (hP : P ⊑ I s) (hdiv : ∀ s, divOK (I s) E)
    (hback : ∀ a, b a → T a ⊑ I (f a)) (hexit : ∀ a, ¬ b a → T a ⊑ Q (g a)) :
    ⦃ P ⦄ iter (fun s => x s >>= fun a =>
        if b a then pure (.inl (f a)) else pure (.inr (g a))) s ⦃ Q; E ⦄ := by
  vcgen [hx] invariants
  | inv1 => I
  all_goals solve_by_elim
```

# Jumps as exceptions
%%%
tag := "logic-layer-jumps-as-exceptions"
%%%

A function whose code is a control-flow graph is verified one block at a time, with one condition
per edge, because its jumps are exceptions.

As {ref "ideas-control-flow-graphs"}[Control-flow graphs] explains, the blocks of a graph run in
the block monad {name}`FVM.BM`, an {name}`ExceptT` whose exceptions are jumps `(l, args)` to a
label `l` with arguments `args`. {name}`FVM.runBM` runs the graph as a loop whose state is the next
jump. A language described by a frame semantics, whose functions are given by steps on frames
({ref "ideas-calls"}[Calls]), verifies its blocks the same way, once the machine layer has brought
its functions to one step per block
({ref "machine-layer-the-proof-pipeline-end-to-end"}[The proof pipeline, end to end]).

`Std.WP`'s rule for {name}`ExceptT` gives the triple of a block an exception postcondition whose
first component maps every jump to an assertion. That map is what a Floyd rule for a graph needs:
an assertion at the entry of every block, the _cut map_. The block entries are the proof's _cut
points_, the places where it puts an assertion.

At a jump, the specification of {name}`FVM.jump` asks for the cut map at the target, and `vcgen`
stops there: it never walks into the target block. So every block is walked once, from its own
entry, and every edge gives one condition. Following each jump into its target instead would walk
a block with two predecessors twice, and a chain of `k` such joins `2^k` times.

```lean
variable {Label Args : Type}

example (l : Label) (args : Args) (Q : α → Pred) (E : (Label × Args → Pred) × EPred) :
    ⦃ E.1 (l, args) ⦄ (jump l args : BM Label Args m α) ⦃ Q; E ⦄ :=
  Spec.jump l args Q E
```

The Floyd rules for graphs are those of loops, with the cut map as the invariant. The partial rule
{name}`FVM.runBM_partial` asks each block, entered where the cut map holds, to return in `Q` and to
jump only where the cut map holds:

```lean
example (blocks : Label × Args → BM Label Args m R) (I : Label × Args → Pred) (Q : R → Pred)
    (E : EPred) (hdiv : ∀ j, divOK (I j) E) (hblocks : ∀ j, ⦃ I j ⦄ blocks j ⦃ Q; (I, E) ⦄) :
    ∀ j, ⦃ I j ⦄ runBM blocks j ⦃ Q; E ⦄ :=
  runBM_partial I hdiv hblocks
```

Its `vcgen` form is registered, with the cut map as its hole. Take a block that runs a command `x`,
then jumps or returns, by a test `b`. `vcgen` leaves four conditions, in this order: the divergence
side condition; `E ⊑ E` for the exceptions of `x` other than jumps, which the graph passes on
unchanged; the jump, where the cut map must hold at the target; and the return. As for a loop, each
is a hypothesis or the reflexivity of `⊑`:

```lean
example (x : Label × Args → BM Label Args m α) (b : α → Bool) (l : α → Label)
    (args : α → Args) (r : α → R) (I : Label × Args → Pred) (T : α → Pred) (Q : R → Pred)
    (E : EPred) (j : Label × Args) (hx : ∀ j, ⦃ I j ⦄ x j ⦃ T; (I, E) ⦄)
    (hdiv : ∀ j, divOK (I j) E) (hjump : ∀ a, b a → T a ⊑ I (l a, args a))
    (hret : ∀ a, ¬ b a → T a ⊑ Q (r a)) :
    ⦃ I j ⦄ runBM (fun j => x j >>= fun a =>
        if b a then jump (l a) (args a) else pure (r a)) j ⦃ Q; E ⦄ := by
  vcgen [hx] invariants
  | inv1 => I
  all_goals solve_by_elim [PartialOrder.rel_refl]
```

The total rule {name}`FVM.runBM_total`, passed to `vcgen` by name, adds a measure on jumps. The
graph runs as one loop that every jump goes round again, so the measure must decrease on every
jump, not only on the jumps that close a cycle of blocks.

A measure on jumps reads only the label and the arguments, so it cannot see a counter that the
blocks keep in the monad's state, such as a loop variable kept in memory, when the jumps pass
nothing along. The graph's rule with a ghost measure, {name}`FVM.runBM_total_ghost_wf`, indexes the
cut map instead, as the loop rule with a ghost measure does
({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]): each block, entered where
`I j n` holds, returns or jumps to a `j'` where `I j' n'` holds at some smaller index `n'`. The cut
map ties the index to the counter. For a loop that counts a variable `i` kept in memory up to `10`,
each round makes two jumps, so the index can be twice the rounds left, plus one at the header: the
cut map at the loop's header can say that `i ≤ 10` and `n = 2 * (10 - i) + 1`, and at its body that
`i < 10` and `n = 2 * (10 - i)`. {name}`FVM.runBM_total_ghost` is the rule at the order of
{name}`Nat`:

```lean
example (blocks : Label × Args → BM Label Args m R) (I : Label × Args → Nat → Pred)
    (Q : R → Pred) (E : EPred)
    (hblocks : ∀ j n, ⦃ I j n ⦄ blocks j ⦃ Q; (fun j' => ⨆ n', ⌜n' < n⌝ ⊓ I j' n', E) ⦄) :
    ∀ j n, ⦃ I j n ⦄ runBM blocks j ⦃ Q; E ⦄ :=
  runBM_total_ghost I hblocks
```

At each jump `vcgen` leaves the join over indices, which the simplification lemmas
{name Lean.Order.iSup_apply}`iSup_apply` and
{name Lean.Order.iSup_prop_eq_exists}`iSup_prop_eq_exists` turn into an existential on assertions
that are functions to `Prop`; the proof then gives the index, such as the one the cut map ties to
the new state. A measure on jumps that reads the state needs no index
({ref "logic-layer-a-measure-in-the-state"}[A measure in the state]).

A function's body is a graph run from one jump, its entry, under the precondition of the
function's caller, which knows nothing of the blocks. {name}`FVM.runBM_partial_entry` and
{name}`FVM.runBM_total_entry` state the two rules from there: a precondition `P` that implies the
cut map at the entry `j` gives the triple of the graph run from `j`. The cut map stays the proof's
own, and the caller's precondition has only to imply its assertion at the entry:

```lean
example (blocks : Label × Args → BM Label Args m R) (I : Label × Args → Pred) (P : Pred)
    (Q : R → Pred) (E : EPred) (j : Label × Args) (hentry : P ⊑ I j)
    (hdiv : ∀ j, divOK (I j) E) (hblocks : ∀ j, ⦃ I j ⦄ blocks j ⦃ Q; (I, E) ⦄) :
    ⦃ P ⦄ runBM blocks j ⦃ Q; E ⦄ :=
  runBM_partial_entry I j hentry hdiv hblocks
```

With a ghost measure, {name}`FVM.runBM_total_entry_ghost_wf` asks the precondition for the cut map
at the entry at some index, `P ⊑ ⨆ n, I j n`.

*Design.* The label and argument types are parameters of the language. A jump passes only
`(l, args)` to the next block, so the arguments carry everything a block needs from earlier blocks
that the monad does not hold. A jump inside nested code leaves the block at once, with no need to
thread the target through the rest of the block.

*Limits.* `vcgen` walks the blocks it can see, as when the graph is written as a `match` on the
label whose arms are the blocks. When blocks are computed from a syntax, a `simp` pass must expose
them first, or the language must give specification lemmas for its syntax. And every block entry
is a cut point, so the cut map needs an assertion at every block, even one with a single
predecessor.

# Contracts of recursive functions
%%%
tag := "logic-layer-contracts-of-recursive-functions"
%%%

A _contract_ of a function `f : C → m R` is a triple for every call,
`∀ c, ⦃ P c ⦄ f c ⦃ Q c; E ⦄`, where a value of `C` describes a call. A group of functions that
call each other is written as one `f`, whose calls `C` name the function and give its arguments,
so the group has one contract. Proved once and registered with `@[spec]`, the contract is what
`vcgen` applies at every call, without unfolding `f`. Here the one condition left links the two
calls:

```lean
example (f : C → m R) (P : C → Pred) (Q : C → R → Pred) (E : EPred)
    (hf : ∀ c, ⦃ P c ⦄ f c ⦃ Q c; E ⦄) (c c' : C) (hc : ∀ r, Q c r ⊑ P c') :
    ⦃ P c ⦄ (f c >>= fun _ => f c') ⦃ Q c'; E ⦄ := by
  vcgen [hf]
  exact hc _
```

A Lean `mutual` block gets one induction motive per function, so it does not fit the rules of this
section: it must first be rewritten as one function over calls.

A recursive function is defined with Lean's keyword `partial_fixpoint`
({ref "ideas-the-fixpoint"}[The fixpoint]) as `f c = F f c`. Here `F` is the definition's _body_
({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]), not a frame semantics:
it makes the recursive calls through its first argument. Lean generates its unfolding equation and
its fixpoint induction principle, and the two rules use one each:

- _Partial correctness_, {name}`FVM.rec_partial`, by fixpoint induction. It suffices to prove the
  body `F g` correct for any `g` assumed to meet the contract. That assumption is the induction
  hypothesis; given to `vcgen`, it is the specification at every recursive call. The rule needs
  {name}`FVM.PartialWP`, and `divOK` at every call.
- _Total correctness_, {name}`FVM.rec_total`, by a measure `μ : C → Nat` on calls. It suffices to
  prove the body correct assuming the contract only for calls of smaller measure. The assumed
  contract has the precondition `⌜μ c' < μ c⌝ ⊓ P c'`, so at each recursive call `vcgen` leaves the
  decrease as a condition, next to the callee's precondition.

```lean
example {f : C → m R} {F : (C → m R) → C → m R}
    (induct : ∀ motive : (C → m R) → Prop, admissible motive →
      (∀ g, motive g → motive (F g)) → motive f)
    (P : C → Pred) (Q : C → R → Pred) (E : EPred) (hdiv : ∀ c, divOK (P c) E)
    (hbody : ∀ g, (∀ c, ⦃ P c ⦄ g c ⦃ Q c; E ⦄) → ∀ c, ⦃ P c ⦄ F g c ⦃ Q c; E ⦄) :
    ∀ c, ⦃ P c ⦄ f c ⦃ Q c; E ⦄ :=
  rec_partial induct P Q hdiv hbody

example {f : C → m R} {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c)
    (P : C → Pred) (Q : C → R → Pred) (μ : C → Nat) (E : EPred)
    (hbody : ∀ c, (∀ c', ⦃ ⌜μ c' < μ c⌝ ⊓ P c' ⦄ f c' ⦃ Q c'; E ⦄) →
      ⦃ P c ⦄ F f c ⦃ Q c; E ⦄) :
    ∀ c, ⦃ P c ⦄ f c ⦃ Q c; E ⦄ :=
  rec_total hunfold P Q μ hbody
```

`partial_fixpoint` also needs the body to be monotone in the recursive call: a more defined callee
gives a more defined body. It finds the proof from the lemmas registered with the attribute
`@[partial_fixpoint_monotone]`; FVM registers several, two of them for graphs. By
{name}`FVM.monotone_runBM`, a graph is monotone in its blocks, and by {name}`FVM.monotone_liftM_BM`,
a block is monotone in a call that it runs. So a function whose body is a graph with its blocks
written out needs no proof of monotonicity; blocks given by a separate function need a lemma of
their own, registered the same way. A language described by a frame semantics never meets this:
its only recursive definition is the big step {name}`FVM.callBig` of {ref "ideas-calls"}[Calls],
whose monotonicity FVM proves once.

A postcondition that relates the state at the end of a call to the state at its start needs a
name for the start. A _contract indexed by a ghost_ gives one: a family of triples
`∀ c g, ⦃ P c g ⦄ f c ⦃ Q c g; E ⦄`. The ghost `g : G` is a value that the proof uses and the
program does not, as a ghost parameter is ({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules
for `iter`]), such as the caller's state. With `P c s₀` asking that the state be `s₀`,
`Q c s₀` can say that the call gives back part of it unchanged. {name}`FVM.rec_partial_ghost` is
the partial rule for such a family: the induction hypothesis holds at every ghost, so a recursive
call can be proved at the ghost of its own start, which need not be the caller's.

```lean
example {G : Type} {f : C → m R} {F : (C → m R) → C → m R}
    (induct : ∀ motive : (C → m R) → Prop, admissible motive →
      (∀ X, motive X → motive (F X)) → motive f)
    (P : C → G → Pred) (Q : C → G → R → Pred) (E : EPred) (hdiv : ∀ c g, divOK (P c g) E)
    (hbody : ∀ X, (∀ c g, ⦃ P c g ⦄ X c ⦃ Q c g; E ⦄) → ∀ c g, ⦃ P c g ⦄ F X c ⦃ Q c g; E ⦄) :
    ∀ c g, ⦃ P c g ⦄ f c ⦃ Q c g; E ⦄ :=
  rec_partial_ghost induct P Q hdiv hbody
```

The total rule for such a family, {name}`FVM.rec_total_ghost_wf`, takes a measure on the call and
the ghost together, `μ c g`, in a well-founded order. The measure takes the ghost, so it may read
the state that the ghost names, such as a depth kept in memory; the body meets the contract at
`(c, g)` assuming it at every call and ghost of smaller measure. {name}`FVM.rec_total_ghost` is its
form with a {name}`Nat` measure.

At a recursive call the program names no ghost. Passed to `vcgen` as it stands, the assumed contract
is used at each call with the ghost found by unifying an equation of the callee's precondition with
the state at the call, when one unifies; otherwise the proof gives the ghost, as a goal that `vcgen`
leaves or by instantiating the contract before `vcgen` walks the body
({ref "logic-layer-a-measure-in-the-state"}[A measure in the state]). When the body reaches the
recursive call in the state it started from, the ghost is the caller's own, and the measure must
decrease through the call's argument.

*Design.* A recursive function cannot be unfolded to the end. A contract is proved once instead,
and each call costs one application of it. A contract proved on the big step also holds on the
machine ({ref "machine-layer-fvmmachinetransfer"}[machine layer]).

*Limits.* A contract says nothing about the parts of the state its postcondition does not mention,
so a caller's facts about them are lost across the call; the contract must state what the callee
keeps, which a contract indexed by the caller's state can do.

# Well-founded measures
%%%
tag := "logic-layer-well-founded-measures"
%%%

Some loops end although no natural number of their state decreases on every round. Take a loop over
pairs `(x, y)` that counts `y` down, and, when `y` is spent, lowers `x` by one and resets `y` to a
fresh value that it reads, an oracle's answer; at `(0, 0)` it leaves. A {name}`Nat` measure that
decreases on every round is at least the number of rounds left. From `(1, 0)` the next state may be
`(0, y)` for any `y`, after which at least `y` more rounds follow, so over the oracles the rounds
left from `(1, 0)` have no bound, and no {name}`Nat` function of `(x, y)` alone is a measure for
{name}`FVM.iter_total`. A measure that also reads the oracle, as a ghost measure may, would have to
count the rounds left from the answers still to come, a count whose own definition recurses on the
pairs lexicographically.

What the proofs of the total rules use of a measure is only that it cannot decrease forever. Pairs
compared _lexicographically_, the first component smaller, or equal and the second smaller, have
that property: the first component can drop only finitely often, and between two drops the second
can too. Yet infinitely many pairs are smaller than `(1, 0)`.

A relation `rel : W → W → Prop` with no infinite descending chain is _well-founded_, Lean's
{name}`WellFounded`, and induction along it is valid. Each total rule of this layer has a
_well-founded form_, with the suffix `_wf`, which takes the proof `hwf : WellFounded rel` as its
first argument and a measure into `W`; its decrease is `⌜rel (μ s') (μ s)⌝` where the rule with a
{name}`Nat` measure asks `⌜μ s' < μ s⌝`. FVM's lexicographic order on pairs of naturals is
{name}`FVM.Measure.lexNat`, a {name}`WellFoundedRelation` on `Nat × Nat`: its field `rel` is the
order, and {name}`FVM.Measure.lexNat_wf` its well-foundedness.

The loop rule {name}`FVM.iter_total_wf` at that order differs from {name}`FVM.iter_total` only in
its first argument, the type of its measure, and the decrease that a back edge asks:

```lean
example (step : S → m (S ⊕ R)) (I : S → Pred) (μ : S → Nat × Nat) (Q : R → Pred) (E : EPred)
    (hstep : ∀ s, ⦃ I s ⦄ step s
      ⦃ fun | .inl s' => ⌜Measure.lexNat.rel (μ s') (μ s)⌝ ⊓ I s' | .inr r => Q r; E ⦄) :
    ∀ s, ⦃ I s ⦄ iter step s ⦃ Q; E ⦄ :=
  iter_total_wf Measure.lexNat_wf I μ hstep
```

The two-phase loop is proved with the state itself as the measure. Counting `y` down keeps `x` and
lowers `y` ({name}`FVM.Measure.lexNat_right`), and the reset lowers `x`, whatever `y` becomes
({name}`FVM.Measure.lexNat_left`).

The other total rules have the same form: the graph rules {name}`FVM.runBM_total_wf` and
{name}`FVM.runBM_total_entry_wf`, whose measure decreases at every jump, the recursion rule
{name}`FVM.rec_total_wf`, at every call, and the machine layer's {name}`FVM.callBig_rec_total_wf`;
the ghost measure's rules {name}`FVM.iter_total_ghost_wf` and {name}`FVM.runBM_total_ghost_wf`
index their invariant or cut map by `W`, and {name}`FVM.rec_total_ghost_wf` measures a call
together with its ghost. The rules
with a {name}`Nat` measure are the well-founded forms at the order of {name}`Nat`, so one proof, by
well-founded induction, serves both.

For `vcgen`, the forms {name}`FVM.Spec.iter_total_wf` and {name}`FVM.Spec.runBM_total_wf` are not
registered, as {name}`FVM.Spec.iter_total` is not
({ref "logic-layer-the-rules-in-vcgen"}[The rules in `vcgen`]). A proof passes one by name with its
order's proof, `vcgen [Spec.iter_total_wf hwf]`, and gives the invariant and the measure after
`invariants`. Taking `hwf` first lets it be passed by position.

*Design.* The order is an argument with its proof, not a type class instance on `W`: one type has
several well-founded orders, pairs lexicographically or by their sum, and the proof chooses the one
its program decreases in. {name}`FVM.Measure.lexNat` writes its relation with `<` on each
component, rather than with the relation of {name}`Nat.lt_wfRel`, which `grind` does not read as
`<`. The decrease that `vcgen` leaves then reads as inequalities: `grind` closes it, and so does
`omega` after {name}`FVM.Measure.lexNat_rel_iff`.

*Limits.* Besides Lean's order of {name}`Nat`, FVM provides one order: the lexicographic order on
pairs. A longer tuple needs its order from the proof, built with Lean's {name}`Prod.lex`, and a
measure into another type with {name}`invImage`; a multiset or an ordinal needs a library that
defines its order.

# A measure in the state
%%%
tag := "logic-layer-a-measure-in-the-state"
%%%

Many loops count with a variable that the program keeps in the monad's state, in memory, rather than
in the loop state. A loop `while (i < 10) i++` whose `i` is a memory cell passes nothing from one
round to the next: a measure on loop states, on jumps or on calls reads none of what changes. A
ghost measure proves such a loop by indexing the invariant, `Inv s n`, but in `vcgen` every back
edge then leaves the join `⨆ n', ⌜n' < n⌝ ⊓ Inv s' n'`: an existential over indices, whose witness
the proof gives, or a `simp` step finds, one condition at a time.

The witness is no real choice. In the counting loop the index is the number of rounds left,
`10 - i`, a function of the state; the proof could give that function once, as it gives a measure
on loop states, and each condition would read it at its own state. An assertion is itself a
function of the monad's state: over the tests' monad, of an oracle and a state, `fun _ s => …`.
Call these the assertions' _arguments_; the measure is a function of the loop state, or of the jump
or the call, and of the assertions' arguments.

`Std.WP` has the device, {name Std.WP.Variant}`Variant`, the measure of its own loop specifications.
A variant `μ` gives a type of values with a well-founded relation and, for a loop state `a` and a
value `n`, the assertion `μ.EvalsTo a n`: the measure at `a` is `n`. At every state it holds for
some value. {name Std.WP.Variant.ofMeasure}`ofMeasure` builds one from a function, such as
`fun _ _ s => 10 - s.mem 0`, where `s.mem 0` is the cell that holds `i`. The assertion
`μ.EvalsBelow a' n`, that the measure at `a'` is smaller than `n` in the variant's order `μ.rel`, is
a join over values too, `⨆ n', μ.EvalsTo a' n' ⊓ ⌜μ.rel n' n⌝`; but for a variant built by
`ofMeasure` into {name}`Nat` it is, at each state, the inequality `10 - s.mem 0 < n`, with no value
left to choose.

{name}`FVM.iter_total_variant` is the total loop rule with a variant. Its premise is a triple of
one step, for every loop state `s` and value `n`: from `μ.EvalsTo s n ⊓ I s`, the step leaves the
loop in `Q`, or goes round to a loop state `s'` where `μ.EvalsBelow s' n ⊓ I s'` holds. Its
conclusion is the loop's triple from `I s`. It is the ghost rule with the index pinned to the
measure's value, the invariant `Inv s n = μ.EvalsTo s n ⊓ I s`, so a back edge asks the decrease
and no witness. The graph rule {name}`FVM.runBM_total_variant` measures jumps the same way;
{name}`FVM.rec_total_variant` measures calls, from the state at each call, and the machine layer
states it for the big step as {name}`FVM.callBig_rec_total_variant`.

For `vcgen`, the loop and graph rules have forms that leave the invariant and the variant as holes:
{name}`FVM.Spec.iter_total_variant` and {name}`FVM.Spec.runBM_total_variant`. Like the other total
forms they are not registered, so a proof passes one by name, `vcgen [Spec.runBM_total_variant]
invariants | inv1 => I | inv2 => .ofMeasure fun (j : J) (o : O) (s : S) => …`, the binders' types
written out, since the hole does not fix them. In each condition `grind` reads the measure as an
equation, its value where the step starts, and an inequality, its value at the target smaller than
that one. The counting loop with its counter in memory, as a graph of three blocks, is proved by
`vcgen` and `grind` alone. A recursion rule is applied first, and its induction hypothesis, passed
to `vcgen`, leaves at each call the decrease from the state there.

The ghost rules keep forms for `vcgen` too, {name}`FVM.Spec.iter_total_ghost_wf` and
{name}`FVM.Spec.runBM_total_ghost_wf`, whose hole is the indexed invariant or cut map. Their
precondition is the invariant at some index, `⨆ n, Inv s n`; for a graph, the entry condition that
`vcgen` leaves, `P ⊑ ⨆ n, I j n`, is then the premise of {name}`FVM.runBM_total_entry_ghost_wf`, so
one form serves a function's body too. These forms take the order as an argument, as the
well-founded forms do, and the index need not be a function of the state. Their conditions keep the
joins over indices, at the entry and at each back edge: `vcgen` takes a join apart only in a
precondition, and `grind` does not unfold a join, nor, at a back edge, find the index that the
existential needs. So the proof runs one `simp only` step between `vcgen` and `grind`, with
{name}`Lean.Order.iSup_apply`, {name}`Lean.Order.iSup_prop_eq_exists` and the lemmas that apply a
meet and a pure assertion to the arguments, for two arguments {name}`FVM.meet_apply_2` and
{name}`Lean.Order.CompleteLattice.ofProp_apply_2`: each join becomes an existential over indices.
Where the invariant pins its index by an equation, `n = …`, the one-point lemmas
{name}`exists_eq_right` and {name}`exists_eq_right_right` in the same step remove the existential;
elsewhere the proof gives the witness. An index that an equation pins to the state is the value of a
variant, whose forms leave no index to choose: the ghost forms serve an index that the state does
not determine, and an order that is not an instance, such as {name}`FVM.Measure.lexNat`, for the
reason that the design note later in this section gives. A lexicographic measure on two counters in
memory takes this road.

Contracts indexed by a ghost meet the same question at a call, where the program names no ghost
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]). Their
assumed contract `∀ c' g', …`, passed to `vcgen` as it stands, leaves the ghost open at each call,
and `vcgen` fills it by unifying an equation of the callee's precondition with the state at the
call. When the precondition pins the ghost so, as `s.mem 0 = g'` does, a ghost that the body changes
before the call needs no instance from the proof: a counter lowered, or an oracle's answer stored.
The decrease stays a condition. An equation that determines the ghost only through arithmetic, as
`s.mem 0 = 2 * g'` does, does not unify, and `vcgen` leaves the ghost as a goal of its own; so the
proof passes the assumed contract at the callee's ghost instead, `vcgen [ih c g']`, the ghost `g'`
written from the caller's: a counter lowered by two under that precondition takes `ih u (g - 1)`.

*Design.* FVM takes `Std.WP`'s variant rather than a measure type of its own: its holes come with
it, and `grind` reads it through `Std.WP`'s lemmas and FVM's unapplied forms of them. A measure on
loop states, as in {ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`], stays the
lighter form when it fits. The rules are derived from the ghost rule, which moves joins out through
a meet: the join of `EvalsBelow` at a back edge, and the join over the measure's values at the
entry. So they ask the assertion lattice to distribute meets over joins
({name}`Lean.Order.PreservesSup`), as `Prop` and the functions into it do; a proof over another
lattice must give that instance. {name Std.WP.Variant.ofMeasure}`ofMeasure` takes its order from the
instance on the value type: `<` on {name}`Nat`, and on pairs Lean's lexicographic instance, whose
decrease `grind` does not read. An order written for `grind`, as {name}`FVM.Measure.lexNat` is, is
not an instance, so a measure in it goes through the ghost forms. FVM adds `grind` lemmas,
{name}`FVM.evalsTo_ofMeasure_eq_2` and its siblings, which rewrite the assertion `μ.EvalsTo a n`
into a function of the arguments before it is applied to them. When the invariant is a constant
assertion such as `fun _ _ => True`, `grind` drops it from the meet before the meet is applied, and
`Std.WP`'s lemmas, stated on the applied assertion, no longer match: the measure's equation and its
decrease would be lost.

*Limits.* The lemmas that read a decrease are for a {name}`Nat` measure, FVM's over one to four
arguments; a measure into another order leaves `EvalsBelow`, which `simp` turns into the order's
relation for the proof to unfold. The measure's values live in `Type`, as the ghost rules' indices
do, and the rules fix the variant's universes: a lemma that takes a variant and passes it to a rule
declares its type `Variant.{0, 0, 0} S Pred`.

# Specifications read off an equation
%%%
tag := "logic-layer-specifications-read-off-an-equation"
%%%

`vcgen` needs a specification lemma for every command it walks, those of the language included: a
primitive of its frame semantics, or a helper that `vcgen` should not unfold. Like a contract, a
lemma with a fixed precondition and postcondition loses what the caller knows and the command does
not mention. The _transformer-style_ specification is stated for every postcondition `Q`; read off
an equation, its precondition is a weakest precondition, so the lemma holds whatever the caller
needs after the command.

Such a lemma is read off an equation. Prove, by unfolding, that the command `x` equals a program
`y` built from {name Pure.pure}`pure`, {name MonadExcept.throw}`throw`, bind, `if` and `match`,
which `vcgen` takes apart with the stock rules. Then `x` has the precondition `wp y Q E` for every
`Q` ({name}`FVM.triple_of_eq`): an exact summary of `x`, stated through a program that `vcgen`
takes apart.

```lean
example {x y : m α} (h : x = y) (Q : α → Pred) (E : EPred) : Triple x (wp y Q E) Q E :=
  triple_of_eq h Q E
```

{name}`FVM.triple_of_eq_wp` gives the same triple with a precondition that implies `wp y Q E`, and
{name}`FVM.triple_wp`, the triple of every program with its own weakest precondition, is the case
`y := x`. The command is unfolded once, in the proof of `x = y`, and the lemma serves every use of
the command after that. The machine layer's tests give the primitives of a frame semantics their
specification lemmas this way, registered with `@[spec]`, and `vcgen` then proves a contract of the
big step without unfolding them.

*Limits.* {name}`FVM.triple_wp` is never registered with `@[spec]`: it matches every program, and
registered it makes `vcgen` loop.

# Reading a triple back
%%%
tag := "logic-layer-reading-a-triple-back"
%%%

A triple is a statement about {name}`wp`. To use it outside the logic, read it back as a statement
about runs. On `ReaderT ρ (ExceptT ε (StateT σ Option))`, {name}`FVM.wp_stack_eq` turns
`wp x Q E r s` into a case analysis of the run `(x r).run s`: the divergence postcondition `E.2 ()`
on {name}`none`, `Q` on a result, and `E.1` on an exception. So from a triple, a start that the
precondition allows, and a run that returns, the postcondition holds:

```lean
example {ρ ε σ : Type} {x : ReaderT ρ (ExceptT ε (StateT σ Option)) α} {P : ρ → σ → Prop}
    {Q : α → ρ → σ → Prop} {E : (ε → σ → Prop) × (Unit → Prop)}
    (h : ⦃ P ⦄ x ⦃ Q; E ⦄) {r : ρ} {s s' : σ} {a : α} (hP : P r s)
    (hrun : (x r).run s = some (.ok a, s')) : Q a r s' := by
  have hwp := h.le_wp r s hP
  rwa [wp_stack_eq, hrun] at hwp
```

Read the same way, a triple whose exception postcondition is {name}`False` on exceptions and
{name}`True` on divergence says: from every start that the precondition allows, the run either
never ends or returns a result that meets the postcondition, and it never throws (so, where a
language throws undefined behaviour as an exception, such a triple rules it out). On the
monad {name}`FVM.SemB`, over any base whose program logic reads through its result view
({name}`FVM.ResultView.Logic`), the machine layer reads triples back the same way
({ref "machine-layer-fvmmachinestacklogic"}[machine layer]).

```lean -show
end Logic
```

# How the parts fit
%%%
tag := "logic-layer-how-the-parts-fit"
%%%

Each rule for loops, graphs and recursive functions proves a triple about the whole fixpoint from
a triple about one round of it, by one of two methods. Fixpoint induction proves partial
correctness, and needs {name}`FVM.PartialWP` with its side condition `divOK`; induction on a
measure proves total correctness, from the unfolding equation alone. A graph runs as a loop over
jumps, so its rules are those of a loop, with the cut map as the invariant. A recursive function's
premise is a triple of its body that assumes the contract at the recursive calls.

:::table +header
*
  * least fixpoint
  * the premise is a triple of
  * partial rule
  * total rule, with a measure on
*
  * a loop {name FVM.iter}`iter`
  * one step, from the invariant
  * {name}`FVM.iter_partial`; for `vcgen`, {name}`FVM.Spec.iter_partial`, registered
  * loop states: {name}`FVM.iter_total`, {name}`FVM.iter_total_wf`; for `vcgen`,
    {name}`FVM.Spec.iter_total`, {name}`FVM.Spec.iter_total_wf`; a measure that reads the state:
    {name}`FVM.iter_total_variant`, for `vcgen` {name}`FVM.Spec.iter_total_variant`
*
  * a graph {name FVM.runBM}`runBM`
  * each block, from the cut map
  * {name}`FVM.runBM_partial`, {name}`FVM.runBM_partial_entry`; for `vcgen`,
    {name}`FVM.Spec.runBM_partial`, registered
  * jumps: {name}`FVM.runBM_total`, {name}`FVM.runBM_total_entry`, and their well-founded forms
    {name}`FVM.runBM_total_wf`, {name}`FVM.runBM_total_entry_wf`; for `vcgen`,
    {name}`FVM.Spec.runBM_total`, {name}`FVM.Spec.runBM_total_wf`; a ghost index of the cut map:
    {name}`FVM.runBM_total_ghost_wf`, {name}`FVM.runBM_total_entry_ghost_wf`; a measure that reads
    the state: {name}`FVM.runBM_total_variant`
*
  * a recursive function
  * the body, given the contract at the recursive calls
  * {name}`FVM.rec_partial`, and {name}`FVM.rec_partial_ghost` for a contract indexed by a ghost
  * calls: {name}`FVM.rec_total`, {name}`FVM.rec_total_wf`; calls and ghosts:
    {name}`FVM.rec_total_ghost`, {name}`FVM.rec_total_ghost_wf`; a measure that reads the state:
    {name}`FVM.rec_total_variant`
:::

A total rule's well-founded form takes a measure in any well-founded order
({ref "logic-layer-well-founded-measures"}[Well-founded measures]).

Two more rules connect the logic to the rest of a proof. {name}`FVM.triple_of_eq` gives a command
of the language the specification lemma that `vcgen` applies inside a step, and
{name}`FVM.wp_stack_eq` reads a proved triple back as a statement about runs, on
`ReaderT ρ (ExceptT ε (StateT σ Option))`.

# What the layer leaves open
%%%
tag := "logic-layer-what-the-layer-leaves-open"
%%%

- A Lean `mutual` block, with one induction motive per function, has no rule; it is rewritten as
  one function over calls ({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of
  recursive functions]).
- A base not built from {name}`Option` or the trace base by the transformers needs an instance of
  {name}`FVM.PartialWP` of its own before the partial rules apply to it
  ({ref "logic-layer-admissible-triples"}[Admissible triples]).

# Reference
%%%
tag := "logic-layer-reference"
%%%

Modules `FVM.Core.Logic.Admissible`, `FVM.Core.Logic.Floyd`, `FVM.Core.Logic.Jumps`,
`FVM.Core.Logic.Calls`, `FVM.Core.Logic.Contracts` and `FVM.Core.Logic.Measure`, gathered by
`FVM.Core.Logic`, one section each. Every section lists its declarations, names the test module that
exercises them, then shows the docstrings.

## `FVM.Core.Logic.Admissible`
%%%
tag := "logic-layer-fvmlogicadmissible"
%%%

Admissibility of partial-correctness triples, for every monad built from {name}`ReaderT`,
{name}`ExceptT` and {name}`StateT` over {name}`Option`
({ref "logic-layer-admissible-triples"}[Admissible triples]).

- {name}`FVM.PartialWP` `m Pred EPred divOK`: the type class; `divOK` is an output of instance
  search.
- {name}`FVM.admissible_triple`, and {name}`FVM.admissible_triple_fun` for a family of triples,
  the motive of fixpoint induction for a loop or a recursive function.
- The instances, one for the base {name}`Option` and one per transformer, with the side conditions
  of the table in that section: {name}`FVM.instPartialWPOption`, {name}`FVM.instPartialWPExceptT`,
  {name}`FVM.instPartialWPStateT` and {name}`FVM.instPartialWPReaderT`. The block monad is an
  {name}`ExceptT`, so it has the instance too.
- {name}`FVM.wp_stack_eq`: on `ReaderT ρ (ExceptT ε (StateT σ Option))`, a `wp` as a case
  analysis of the run ({ref "logic-layer-reading-a-triple-back"}[Reading a triple back]).
- {name}`FVM.not_wp_total_of_diverges`: on the same monad, a run that diverges from `r, s`
  violates every triple whose divergence postcondition is `fun _ => False` and whose precondition
  holds at `r, s`.

Tests: `FVM.Tests.Core.Logic.Admissible`. Instance search finds {name}`FVM.PartialWP` on the monad
built from the three transformers over {name}`Option`, with and without the reader, and on the block
monad over it; the side condition reduces as in the table.

{docstring FVM.PartialWP}

{docstring FVM.admissible_triple}

{docstring FVM.admissible_triple_fun}

{docstring FVM.wp_stack_eq}

{docstring FVM.not_wp_total_of_diverges}

## `FVM.Core.Logic.Floyd`
%%%
tag := "logic-layer-fvmlogicfloyd"
%%%

Floyd rules for {name}`FVM.iter`, for any {name Std.WP.WPMonad}`WPMonad` with the order
type classes, and their `vcgen` specifications.

- {name}`FVM.iter_partial` and {name}`FVM.iter_total`: the partial and the total rule;
  {name}`FVM.iter_total_ghost`: the total rule with a ghost measure
  ({ref "logic-layer-floyd-rules-for-iter"}[Floyd rules for `iter`]).
- {name}`FVM.iter_total_wf` and {name}`FVM.iter_total_ghost_wf`: their well-founded forms, with a
  measure or an index in any type with a well-founded relation, whose well-foundedness is their
  first argument ({ref "logic-layer-well-founded-measures"}[Well-founded measures]). Every total
  loop rule follows from {name}`FVM.iter_total_ghost_wf`: {name}`FVM.iter_total_ghost` is its case
  at {name}`Nat`, {name}`FVM.iter_total_wf` its case with the measure as the index, and
  {name}`FVM.iter_total` the latter's case at {name}`Nat`.
- {name}`FVM.triple_step_kont`: one unfolding of a loop, used by the partial rule.
- {name}`FVM.Spec.iter_partial`: registered `@[spec low]`. Its invariant is a hole of type
  {name}`FVM.LoopInv`, filled with `vcgen invariants | inv1 => …`; `vcgen` then emits the entry
  condition, the divergence side condition and the step's conditions.
- {name}`FVM.Spec.iter_total`: not registered. Its holes are the invariant and a measure of type
  {name}`FVM.LoopMeasure`, filled with `vcgen [Spec.iter_total] invariants | inv1 => … | inv2 => μ`.
- {name}`FVM.Spec.iter_total_wf`: not registered, passed with the order's well-foundedness,
  `vcgen [Spec.iter_total_wf hwf]`. Its measure's hole has the type {name}`FVM.LoopMeasureWF`.
- {name}`FVM.Spec.iter_total_ghost_wf` and {name}`FVM.Spec.iter_total_ghost`: not registered; the
  ghost rules from the invariant at some index, the indexed invariant a hole of type
  {name}`FVM.GhostLoopInv` ({ref "logic-layer-a-measure-in-the-state"}[A measure in the state]).
- {name}`FVM.iter_total_variant` and its form {name}`FVM.Spec.iter_total_variant`, not registered:
  the total rule with a measure that reads the state, a {name Std.WP.Variant}`Variant`, whose hole
  is filled with `Variant.ofMeasure`. Both need `PreservesSup (meet P)` on the assertions.
- {name}`FVM.evalsTo_ofMeasure_eq_1` to {name}`FVM.evalsTo_ofMeasure_eq_4` and
  {name}`FVM.evalsBelow_ofMeasure_eq_1` to {name}`FVM.evalsBelow_ofMeasure_eq_4`, `@[grind =]`:
  the value and the decrease of `Variant.ofMeasure f` as assertions over one to four state
  arguments, unapplied; the decrease for a {name}`Nat` measure.
- {name}`FVM.meet_eq_and_1` to {name}`FVM.meet_eq_and_4`, `@[grind =]`: the meet of assertions
  over one to four state arguments is their pointwise conjunction. The pattern is the unapplied
  meet, which lets `grind` split the back-edge postcondition once `vcgen` has applied it.
- {name}`FVM.meet_apply_1` to {name}`FVM.meet_apply_4`, `@[simp]`: the same, applied to the
  state arguments.

The step postconditions of the rules and of their specifications are the same `match` on the
step's result, so applying a rule directly or through its specification gives the same conditions.
On assertions over a state, `vcgen` reduces that `match` at a literal `.inl` or `.inr`; over an
abstract `Pred`, as in the example of {ref "logic-layer-the-rules-in-vcgen"}[The rules in `vcgen`],
the conditions keep it, and `simp` reduces it.

Tests: `FVM.Tests.Core.Logic.Floyd` proves one loop with both rules, through `vcgen` and by applying
the rules directly, and a two-phase loop with a lexicographic measure
({name}`FVM.Spec.iter_total_wf`, {name}`FVM.iter_total_wf`); then loops whose counters are in
memory: counting up with a variant and with an indexed invariant, a loop bounded by a choice, and
the two-phase loop at {name}`FVM.Measure.lexNat` through {name}`FVM.Spec.iter_total_ghost_wf`.

{docstring FVM.iter_partial}

{docstring FVM.iter_total}

{docstring FVM.iter_total_ghost}

{docstring FVM.iter_total_wf}

{docstring FVM.iter_total_ghost_wf}

{docstring FVM.triple_step_kont}

{docstring FVM.Spec.iter_partial}

{docstring FVM.Spec.iter_total}

{docstring FVM.Spec.iter_total_wf}

{docstring FVM.LoopMeasureWF}

{docstring FVM.GhostLoopInv}

{docstring FVM.Spec.iter_total_ghost_wf}

{docstring FVM.Spec.iter_total_ghost}

{docstring FVM.iter_total_variant}

{docstring FVM.Spec.iter_total_variant}

{docstring FVM.evalsTo_ofMeasure_eq_2}

{docstring FVM.evalsBelow_ofMeasure_eq_2}

{docstring FVM.meet_eq_and_1}

{docstring FVM.meet_eq_and_4}

{docstring FVM.meet_apply_1}

{docstring FVM.meet_apply_4}

## `FVM.Core.Logic.Jumps`
%%%
tag := "logic-layer-fvmlogicjumps"
%%%

Control-flow graphs with jumps as exceptions
({ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]).

- {name}`FVM.BM` `Label Args m`: an `abbrev`, so every {name}`ExceptT` instance applies.
- {name}`FVM.jump` `l args`, and {name}`FVM.blockStep` `x`, which reads the block's result with
  {name}`FVM.jumpOrRet`.
- {name}`FVM.runBM` `blocks j` (the code names the parameter `body`), and {name}`FVM.runBM_unfold`,
  which unfolds it once.
- {name}`FVM.runBM_partial` and {name}`FVM.runBM_total`: the Floyd rules for graphs, through
  {name}`FVM.triple_blockStep`, which turns a block triple into a loop-step triple;
  {name}`FVM.runBM_total_wf`, the total rule's well-founded form, of which {name}`FVM.runBM_total`
  is the case at {name}`Nat`; {name}`FVM.runBM_total_ghost_wf` and {name}`FVM.runBM_total_ghost`,
  the total rule with a cut map indexed by a ghost measure.
- Specifications for `vcgen`: {name}`FVM.Spec.jump` (`@[spec]`: a jump meets the cut map at its
  target), {name}`FVM.Spec.blockStep` (`@[spec]`: a block step is its block, with the jump and
  return postconditions read off the step's postcondition), {name}`FVM.Spec.runBM_partial`
  (`@[spec low]`: the cut map as a hole of type {name}`FVM.CutMap`), {name}`FVM.Spec.runBM_total`
  (not registered; cut map and a measure of type {name}`FVM.JumpMeasure` as holes) and
  {name}`FVM.Spec.runBM_total_wf` (not registered, passed with the order's well-foundedness; a
  measure of type {name}`FVM.JumpMeasureWF`). A proved contract of a particular graph, registered
  `@[spec]`, takes precedence over the low-priority generic one.
- Ghost measures for `vcgen`, not registered: {name}`FVM.Spec.runBM_total_ghost_wf` and
  {name}`FVM.Spec.runBM_total_ghost`, from the cut map at some index, the indexed cut map a hole of
  type {name}`FVM.GhostCutMap`; {name}`FVM.runBM_total_variant` and its form
  {name}`FVM.Spec.runBM_total_variant`, with a measure on jumps that reads the state, a
  {name Std.WP.Variant}`Variant` ({ref "logic-layer-a-measure-in-the-state"}[A measure in the
  state]).
- {name}`FVM.blockStep_pure`, {name}`FVM.blockStep_jump`, {name}`FVM.blockStep_lift_bind` and
  {name}`FVM.blockStep_lift` (`@[simp]`): {name}`FVM.blockStep` on the shapes of a block.
  {name}`FVM.blockStep_mono`: {name}`FVM.blockStep` is monotone.
- {name}`FVM.monotone_runBM` and {name}`FVM.monotone_liftM_BM`: registered
  `@[partial_fixpoint_monotone]`. With them `partial_fixpoint` accepts a recursive function whose
  body is a graph with its blocks written out, and its recursive calls lifted into blocks; blocks
  given by a separate function need a monotonicity lemma of their own.

With these, `vcgen` on `runBM blocks j`, where `blocks` is a `match` on the label whose arms are the
blocks, leaves one condition per jump of the graph (and one per throw or return inside a block),
plus the entry condition, the divergence side condition, one condition on the exceptions other than
jumps for each command used through its own specification, and, if the `match` has a catch-all
arm, one for the labels that no other arm names. Their number is linear in the size of the graph.

Tests: `FVM.Tests.Core.Logic.Jumps`: a loop as a two-block graph, partial and total, with a
{name}`Nat` measure and with a lexicographic one; a graph whose
two branches join, where the join is verified once from its cut-map entry; a counting loop whose
counter is in the state, by the ghost rule, and through `vcgen` with the indexed cut map and with a
variant; the {name}`FVM.blockStep` normal forms; and runs of
{name}`FVM.runBM`.

{docstring FVM.BM}

{docstring FVM.jump}

{docstring FVM.blockStep}

{docstring FVM.runBM}

{docstring FVM.runBM_partial}

{docstring FVM.runBM_total}

{docstring FVM.runBM_total_wf}

{docstring FVM.runBM_total_ghost_wf}

{docstring FVM.Spec.runBM_total_wf}

{docstring FVM.JumpMeasureWF}

{docstring FVM.GhostCutMap}

{docstring FVM.Spec.runBM_total_ghost_wf}

{docstring FVM.Spec.runBM_total_ghost}

{docstring FVM.runBM_total_variant}

{docstring FVM.Spec.runBM_total_variant}

{docstring FVM.triple_blockStep}

{docstring FVM.blockStep_pure}

{docstring FVM.blockStep_jump}

{docstring FVM.blockStep_lift_bind}

{docstring FVM.blockStep_lift}

{docstring FVM.monotone_runBM}

{docstring FVM.monotone_liftM_BM}

## `FVM.Core.Logic.Calls`
%%%
tag := "logic-layer-fvmlogiccalls"
%%%

Contracts of recursive functions
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]). A
function, or a group of functions that call each other written as one function, is one least
fixpoint `f : C → m R` over call descriptions `C`.

- {name}`FVM.rec_partial`: pass it the fixpoint induction principle of `f`, `f.fixpoint_induct` for
  a `partial_fixpoint` definition. Needs {name}`FVM.PartialWP` and `divOK (P c) E` for every call.
- {name}`FVM.rec_total`: pass it the unfolding equation of `f`, `f.eq_1`, with the body given
  explicitly as `(F := …)`, which Lean does not infer from the equation. Passed to `vcgen` as a
  local specification, the assumed contract leaves the decrease as a condition at each call. Any
  divergence postcondition.
- {name}`FVM.rec_total_wf`: its well-founded form, the order's well-foundedness first;
  {name}`FVM.rec_total` is its case at {name}`Nat`.

Tests: `FVM.Tests.Core.Logic.Calls`: a recursive function whose body is a graph with a recursive
call in the middle of a block, proved partially and totally, then registered as `@[spec]` and used
by a caller; a caller of a graph through its registered contract, which `vcgen` uses at both
calls without unfolding the callee; and Ackermann's function, whose arguments decrease only
lexicographically, by {name}`FVM.rec_total_wf`.

{docstring FVM.rec_partial}

{docstring FVM.rec_total}

{docstring FVM.rec_total_wf}

## `FVM.Core.Logic.Contracts`
%%%
tag := "logic-layer-fvmlogiccontracts"
%%%

Specifications read off an equation, contracts indexed by a ghost, and the graph rules from an
entry jump ({ref "logic-layer-specifications-read-off-an-equation"}[Specifications read off an
equation]; {ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions];
{ref "logic-layer-jumps-as-exceptions"}[Jumps as exceptions]). The first three rules are generic in
the {name Std.WP.WP}`WP` instance, the others in the {name Std.WP.WPMonad}`WPMonad` instance.

- {name}`FVM.triple_wp`, {name}`FVM.triple_of_eq` and {name}`FVM.triple_of_eq_wp`: a program's
  triple with a weakest precondition, its own or that of a program equal to it. Not registered.
- {name}`FVM.rec_partial_ghost`: {name}`FVM.rec_partial` for a family of contracts indexed by a
  ghost as well as by the call. Needs {name}`FVM.PartialWP` and `divOK (P c g) E` for every call and
  ghost.
- {name}`FVM.rec_total_ghost_wf` and {name}`FVM.rec_total_ghost`: the total rule for such a family,
  with a measure on the call and the ghost.
- {name}`FVM.rec_total_variant`: the total rule with a measure on calls that reads the state, a
  {name Std.WP.Variant}`Variant` ({ref "logic-layer-a-measure-in-the-state"}[A measure in the
  state]).
- {name}`FVM.runBM_partial_entry`, {name}`FVM.runBM_total_entry` and
  {name}`FVM.runBM_total_entry_wf`: {name}`FVM.runBM_partial`, {name}`FVM.runBM_total` and
  {name}`FVM.runBM_total_wf` from a precondition that implies the cut map at the entry jump;
  {name}`FVM.runBM_total_entry_ghost_wf`: {name}`FVM.runBM_total_ghost_wf` from a precondition that
  implies the cut map at the entry at some index.

Tests: `FVM.Tests.Core.Logic.Contracts`, on the programs of `FVM.Tests.Core.Logic.Calls`: a
specification read off an equation and proved by `vcgen` without unfolding the program; a recursive
function's contract indexed by the caller's state, which the function keeps, by one fixpoint
induction, and totally, with a measure on the call and with one that also reads the ghost; the
diamond-shaped graph of those tests from a caller's precondition that implies only the cut map at
the entry, partially and totally, the latter also by the well-founded rule; and the counting loop
of `FVM.Tests.Core.Logic.Jumps`, whose counter is in the state, from its entry; and a recursion
that counts a counter in memory down, with a variant on calls and with contracts indexed by the
counter, whose ghost `vcgen` finds at the call.

{docstring FVM.triple_of_eq}

{docstring FVM.rec_partial_ghost}

{docstring FVM.rec_total_ghost_wf}

{docstring FVM.rec_total_variant}

{docstring FVM.runBM_partial_entry}

{docstring FVM.runBM_total_entry}

{docstring FVM.runBM_total_entry_wf}

{docstring FVM.runBM_total_entry_ghost_wf}

## `FVM.Core.Logic.Measure`
%%%
tag := "logic-layer-fvmlogicmeasure"
%%%

Well-founded orders for the measures of the total rules' well-founded forms
({ref "logic-layer-well-founded-measures"}[Well-founded measures]).

- {name}`FVM.Measure.lexNat`: the lexicographic order on {name}`Nat` `×` {name}`Nat`, as a
  {name}`WellFoundedRelation`, its relation written with `<` on each component;
  {name}`FVM.Measure.lexNat_wf`, its well-foundedness, the first argument of a rule.
- {name}`FVM.Measure.lexNat_left` (the first component decreases), {name}`FVM.Measure.lexNat_right`
  (it stays and the second decreases), and {name}`FVM.Measure.lexNat_rel_iff`, the order as a
  disjunction of inequalities, for `omega` and `grind`.

At the order of {name}`Nat`, `Nat.lt_wfRel.wf` passed with `(rel := (· < ·))` keeps the decreases
written with `<`: `grind` does not read the relation of {name}`Nat.lt_wfRel` as `<`.

Tests: `FVM.Tests.Core.Logic.Measure` checks the order at concrete pairs; the tests of
`FVM.Core.Logic.Floyd`, `FVM.Core.Logic.Jumps`, `FVM.Core.Logic.Calls` and
`FVM.Core.Machine.Contracts` use it as a measure.

{docstring FVM.Measure.lexNat}

{docstring FVM.Measure.lexNat_wf}

{docstring FVM.Measure.lexNat_left}

{docstring FVM.Measure.lexNat_right}

{docstring FVM.Measure.lexNat_rel_iff}

## Using the logic layer
%%%
tag := "logic-layer-using-the-logic-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a loop invariant
  * partial correctness of an {name FVM.iter}`iter`
  * `vcgen … invariants | inv1 => I` (through {name}`FVM.Spec.iter_partial`), or
    {name}`FVM.iter_partial`
*
  * an invariant and a measure
  * total correctness of an {name FVM.iter}`iter`
  * `vcgen [Spec.iter_total] invariants | inv1 => I | inv2 => μ`, or {name}`FVM.iter_total`
*
  * a cut map on block entries
  * partial correctness of a graph
  * `vcgen … invariants | inv1 => I` on {name FVM.runBM}`runBM` (through
    {name}`FVM.Spec.runBM_partial`), or {name}`FVM.runBM_partial`
*
  * a cut map and a measure on jumps
  * total correctness of a graph
  * `vcgen [Spec.runBM_total] …`, or {name}`FVM.runBM_total`
*
  * a measure in a well-founded order, such as a pair compared lexicographically, with its proof
    of well-foundedness
  * total correctness of a loop, a graph or a recursive function
  * `vcgen [Spec.iter_total_wf hwf] …`, `vcgen [Spec.runBM_total_wf hwf] …`,
    {name}`FVM.iter_total_wf`, {name}`FVM.runBM_total_wf`, {name}`FVM.rec_total_wf`; for pairs,
    `hwf` is {name}`FVM.Measure.lexNat_wf`
*
  * a contract and fixpoint induction
  * partial correctness of a recursive function
  * {name}`FVM.rec_partial` `f.fixpoint_induct …`
*
  * a contract and a measure on calls
  * total correctness of a recursive function
  * {name}`FVM.rec_total` `(F := …) f.eq_1 …`
*
  * a contract indexed by a ghost, such as the caller's state, and fixpoint induction
  * partial correctness of a recursive function, with postconditions that relate the end of a call
    to its start
  * {name}`FVM.rec_partial_ghost` `f.fixpoint_induct …`
*
  * a cut map, and a caller's precondition that implies it at the entry jump
  * the triple of a graph from its entry, under the caller's precondition
  * {name}`FVM.runBM_partial_entry`, {name}`FVM.runBM_total_entry`
*
  * a proof that a command equals a program that `vcgen` takes apart
  * a specification lemma of the command for every postcondition
  * {name}`FVM.triple_of_eq`, the lemma it gives registered with `@[spec]`
:::
