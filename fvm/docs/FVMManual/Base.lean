import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The base layer" =>
%%%
tag := "base-layer"
%%%

A program in FVM is a computation in the language's monad, and its loops may never end. For proofs
to rewrite programs with Lean's `=`, such a loop needs a meaning that is itself a computation of the
monad, and proof principles to reason about it.

The base layer gives every loop that meaning. It has one loop operator, {name}`FVM.iter`, and takes
as the meaning of a loop the least solution of the loop's equation, in an order that ranks
computations by how defined they are. A run that never ends then has a meaning too, a computation
that gives no result (over {name}`Option`, the least one), and is not an error. Control-flow
graphs, the machine and the big-step call of the higher layers are all built from this operator.

- {ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]: the one form of every
  loop.
- {ref "background-order-and-fixpoints"}[Order and fixpoints]: the order by definedness, and the
  loop as the least fixpoint in it.
- {ref "background-proof-principles"}[Proof principles]: fixpoint induction and the
  prefixed-point rule, and what each can prove.
- {ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a monad]: two type classes of
  Lean's core, and one of FVM's own.
- {ref "base-layer-changing-the-monad-under-a-loop"}[Changing the monad under a loop] and
  {ref "base-layer-recursion-through-a-loop"}[Recursion through a loop]: moving a theorem to
  another monad, and defining a recursive function whose recursive call is inside a loop.

The chapter assumes Lean 4, monads and monad transformers. Each example applies a result to
arbitrary parameters, declared with `variable`, and the {ref "base-layer-reference"}[reference]
lists the declarations.

```lean -show
namespace Base
```

# A loop is a step function
%%%
tag := "base-layer-a-loop-is-a-step-function"
%%%

A loop is written as a _step function_ `step : S → m (S ⊕ R)` in a monad `m`. Its argument is the
_loop state_, of a type `S`. Returning `.inl s'` goes round again from the state `s'`; returning
`.inr r` leaves the loop with the result `r`. Each run of the step function is one _step_ of the
loop. The _loop operator_ {name}`FVM.iter` runs the loop: `iter step s` takes steps from `s` until
one leaves, and returns its result.

The loop state can be anything, such as the next block of a control-flow graph or the stack of a
machine. So one operator fits every loop, and every fact about loops is proved once, about it.

Every loop satisfies its _unfolding equation_: the loop is one step, then the loop again or the
exit. FVM writes the second half with the _loop continuation_ {name}`FVM.kont`: `kont X` sends
`.inl s'` to `X s'` and `.inr r` to `pure r`. Every statement about {name}`FVM.iter` is written
with {name}`FVM.kont` rather than with a `match` of its own, so the statements rewrite with one
another. The examples of this chapter range over a monad `m` with {name}`LawfulMonad` and two type
classes of Lean's core, {name Lean.Order.CCPO}`CCPO` and {name Lean.Order.MonoBind}`MonoBind`,
which order the computations by how defined they are and make bind preserve that order; the next
section explains both:

```lean
open Lean.Order FVM

variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]
  {S R : Type}

example (X : S → m R) (s : S) (r : R) : kont X (.inl s) = X s ∧ kont X (.inr r) = pure r :=
  ⟨rfl, rfl⟩

example (step : S → m (S ⊕ R)) (s : S) : iter step s = (step s >>= kont (iter step)) :=
  iter_unfold step s
```

# Order and fixpoints
%%%
tag := "background-order-and-fixpoints"
%%%

The unfolding equation does not fix the meaning of a loop that may never end. FVM takes its least
solution, in an order of computations by definedness.

## Computations ordered by definedness
%%%
tag := "background-computations-ordered-by-definedness"
%%%

FVM compares two computations `x y : m α` of the same type by how defined they are.
{name Lean.Order.PartialOrder.rel}`x ⊑ y` reads "`x` is at most as defined as `y`": where `x` gives
a result, `y` gives the same one, and `y` may give a result where `x` gives none. The order is a
{name}`PartialOrder`: reflexive, transitive and antisymmetric. A monad of FVM gets it from the
type class {name}`CCPO`, which extends {name}`PartialOrder` (next section).

On {name}`Option` the order is _flat_: {name Option.none}`none`, the computation with no result, is
below every computation, and `some a` is below only itself.

```lean
variable {α σ ε ρ : Type}

example (x : Option α) : none ⊑ x :=
  FlatOrder.rel.bot

example {a b : α} (h : some a ⊑ some b) : a = b := by
  cases _root_.Option.eq_of_some_le h; rfl
```

The transformers carry the order out from the monad inside them. {name}`ExceptT` orders a
computation by its run in the inner monad, so a thrown exception counts as a value of the inner
monad, exactly as defined as a returned value. {name}`StateT` and {name}`ReaderT` are functions of
a state or a reader value, ordered pointwise:

```lean
example (x y : ExceptT ε m α) : x ⊑ y ↔ x.run ⊑ y.run := Iff.rfl
example (x y : StateT σ m α) : x ⊑ y ↔ ∀ s, x s ⊑ y s := Iff.rfl
example (x y : ReaderT ρ m α) : x ⊑ y ↔ ∀ r, x r ⊑ y r := Iff.rfl
```

## Chains and the bottom
%%%
tag := "background-chains-and-the-bottom"
%%%

A _chain_ ({name}`chain`) is a set of computations any two of which are comparable, such as a
sequence `x₀ ⊑ x₁ ⊑ x₂ ⊑ …` of better and better approximations. An _upper bound_ of the chain is
a computation above every element of it, in the order `⊑`. Its _supremum_ is its least upper bound:
an upper bound below every other one. An order is _chain-complete_ when every chain has a
supremum. {name}`CCPO` is Lean's type class for it. The type class only states that the supremum
exists, so Lean picks it, {name Lean.Order.CCPO.csup}`csup`, by classical choice, which a proof can
use but which does not compute ({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with
fuel]).

```lean
example {c : m α → Prop} (hc : chain c) {x : m α} (hx : c x) : x ⊑ CCPO.csup hc :=
  le_csup hc hx

example {c : m α → Prop} (hc : chain c) {y : m α} (h : ∀ x, c x → x ⊑ y) :
    CCPO.csup hc ⊑ y :=
  csup_le hc h
```

The empty set is a chain too. Every computation is an upper bound of it, so its supremum is
the least computation of all, the _bottom_ {name Lean.Order.bot}`⊥`. FVM reads it as a run that
never ends, a _divergence_
({ref "background-why-divergence-is-the-bottom"}[Why divergence is not an outcome]). At
{name}`Option` the bottom equals {name Option.none}`none`; since `⊥` does not compute, the proof
that follows compares the two in the order. On a monad built from transformers over {name}`Option`,
the bottom gives {name Option.none}`none` from every state and reader value.

```lean
example (x : m α) : (⊥ : m α) ⊑ x :=
  bot_le x

theorem bot_eq_none : (⊥ : Option α) = none :=
  PartialOrder.rel_antisymm (bot_le _) FlatOrder.rel.bot
```

## A loop as a least fixpoint
%%%
tag := "background-a-loop-as-a-least-fixpoint"
%%%

Read as an equation `X s = (step s >>= kont X)` for an unknown `X : S → m R`, the unfolding
equation can have many solutions. Take a step that always goes round, `step s = pure (.inl s)`.
Every `X` then solves the equation:

```lean
example (step : S → m (S ⊕ R)) (hstep : ∀ s, step s = pure (.inl s)) (X : S → m R) (s : S) :
    (step s >>= kont X) = X s := by
  rw [hstep, pure_bind, kont_inl]
```

FVM takes the least solution, which is `⊥` here
({ref "background-showing-a-loop-is-below-something"}[Showing a loop is below something]). The
_body_ of a recursive definition is its right-hand side, as a map `F` from a candidate `X` for the
recursive call; here `F` maps `X` to `fun s => step s >>= kont X`. A solution is a _fixpoint_
of `F`, an `X` with `F X = X`. By {name}`MonoBind`, bind preserves the order in both of its
arguments, so `F` is _monotone_: a more defined `X` gives a more defined `F X`. Lean's keyword
`partial_fixpoint` defines a function as the least fixpoint of a monotone body, and
{name}`FVM.iter` is defined with it.

Lean builds the least fixpoint from `⊥` by applying the body: `⊥`, `F ⊥`, `F (F ⊥)`, and so on,
each approximation below the next. The supremum of all these finite approximations need not be a
fixpoint yet: `F` is only monotone, nothing makes it preserve suprema, so applying `F` to that
supremum may give a more defined computation still. Lean then goes on applying `F` from there, and
takes a supremum again wherever a sequence of approximations has no last one. The least fixpoint is
the supremum of all the approximations.

For a loop, the finite approximations are its unrollings: `k` applications of the body to `⊥`
give the loop run for at most `k` steps, which continues with `⊥` where it has not left by then.
The {ref "iteration-layer-running-a-loop-with-fuel"}[iteration layer] runs loops with them, and
shows that over {name}`Option` they find every result of the loop, although the construction may
go past them.

## Why a least fixpoint
%%%
tag := "base-layer-why-a-least-fixpoint"
%%%

FVM takes the least fixpoint rather than another meaning of a loop. Lean's own `while` loop is
defined with {name}`repeatM`. A program runs it by looping, but in a proof {name}`repeatM` stands
for a solution of the unfolding equation picked by classical choice: _some_ solution, not the
least. For a loop that never ends, any function constant along the run is a solution, so no proof
can tell which one {name}`repeatM` is.

Two other meanings would cost more. A count of steps as the meaning would make every statement
carry that count; FVM keeps such fuel as a way to run loops
({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]). Taking the possibly
infinite sequence of steps as the meaning would make two programs equal only up to an equivalence
on such sequences; the least fixpoint makes equal programs equal with Lean's `=`, so proofs can
rewrite.

## Why divergence is not an outcome
%%%
tag := "background-why-divergence-is-the-bottom"
%%%

Every loop and every call of FVM is a least fixpoint, so a run that never ends has no value, and
is not an error. What it keeps depends on the base, the innermost monad of the language's monad
({ref "bases-what-a-base-is"}[What a base is]): nothing over {name}`Option` and the log base,
where it is `⊥`, and the events it emitted over the trace base.

This keeps divergence apart from _outcomes_, the ways in which a run stops without a result, other
than running forever. A language throws its outcomes through {name}`ExceptT` (undefined
behaviour, for instance, may be one), and the exception postcondition of the program logic has a
component for them, read at the thrown outcome
({ref "background-exception-postconditions"}[Exception postconditions]). The separation matters
both ways:

- If an outcome were `⊥`, every property proved by fixpoint induction would hold of it, since
  every property that fixpoint induction proves holds of `⊥`
  ({ref "background-fixpoint-induction"}[Fixpoint induction]).
  Such a proof could not then exclude the outcome.
- If divergence were an outcome, a proof that excludes outcomes would reject every program meant to
  run forever.

With the two apart, an exception postcondition constrains each one on its own.

# Proof principles
%%%
tag := "background-proof-principles"
%%%

A definition by `partial_fixpoint` comes with two proof principles: its unfolding equation, which
every fixpoint satisfies, and fixpoint induction, which only the least fixpoint satisfies. The
prefixed-point rule is a case of fixpoint induction.

## Fixpoint induction
%%%
tag := "background-fixpoint-induction"
%%%

A property of a least fixpoint is proved along its construction: it must hold of `⊥`, survive one
application of the body, and survive suprema. A property is _admissible_ ({name}`admissible`) when,
for every chain whose elements all have it, the supremum has it too. The empty chain counts, so an
admissible property holds of `⊥`.

_Fixpoint induction_ is the resulting rule: if a property is admissible, and the body maps every
candidate that has it to one that has it, then the least fixpoint has it. For {name}`FVM.iter`, and
a property `P` of candidates, the rule is {name}`FVM.iter.fixpoint_induct`:

```lean
example (step : S → m (S ⊕ R)) (P : (S → m R) → Prop) (hadm : admissible P)
    (hstep : ∀ X, P X → P (fun s => step s >>= kont X)) : P (iter step) :=
  iter.fixpoint_induct step P hadm hstep
```

Admissible properties are built from a few kinds. On a flat order, a property `P` is admissible as
soon as it holds of the bottom, since the supremum of a chain is then one of its elements or the
bottom. "Below a fixed `c`" is admissible in every chain-complete order. And admissibility
survives "for every": if `P` is admissible, "`P (X s)` for every `s`" is an admissible property of
`X`:

```lean
example (P : Option α → Prop) (h : P none) : admissible P :=
  admissible_flatOrder (b := none) P h

example (c : m α) : admissible (fun x : m α => x ⊑ c) :=
  fun _ hc h => csup_le hc h

example {P : m R → Prop} (hP : admissible P) :
    admissible (fun X : S → m R => ∀ s, P (X s)) :=
  admissible_pi _ fun s => adm_at s hP
```

## Why fixpoint induction needs admissibility
%%%
tag := "background-why-fixpoint-induction-needs-admissibility"
%%%

Fixpoint induction proves only what the bottom satisfies. Take the property "is not `⊥`", which
over {name}`Option` says that the run ends. For the step that always goes round, the body maps
every candidate to itself, so it preserves the property. Yet that loop is `⊥`, as the next section
shows. The rule fails at the start: the property is false of `⊥`, so it is not admissible.

```lean
example : ¬ admissible (fun x : m α => x ≠ ⊥) :=
  not_admissible_of_not_bot fun h => h rfl
```

So termination, and every property that rejects divergence, needs another argument: induction on a
_measure_, a natural number on loop states that decreases each time the loop goes round, using
only the unfolding equation
({ref "background-partial-and-total-correctness"}[Partial and total correctness]). An equation
`x = c` is not admissible either, unless `c` is `⊥`, so FVM proves an equation between loops as two
inequalities.

## Showing a loop is below something
%%%
tag := "background-showing-a-loop-is-below-something"
%%%

A candidate `X` is a _prefixed point_ of the body `F` when `F X ⊑ X`: one more round of the body
stays below `X`. The _prefixed-point rule_ says that the least fixpoint is below every prefixed
point. It is fixpoint induction with the property "below `X`", which is admissible, so it has no
side condition. For {name}`FVM.iter` it is {name}`FVM.iter_le_of_prefixed`:

```lean
example (step : S → m (S ⊕ R)) (X : S → m R) (h : ∀ s, (step s >>= kont X) ⊑ X s) :
    iter step ⊑ X :=
  iter_le_of_prefixed h
```

It shows that the step that always goes round gives the bottom. `⊥` is a prefixed point, since one
round of the body changes nothing, so the loop is below `⊥`:

```lean
example (step : S → m (S ⊕ R)) (hstep : ∀ s, step s = pure (.inl s)) : iter step = ⊥ :=
  PartialOrder.rel_antisymm
    (iter_le_of_prefixed fun s => by rw [hstep, pure_bind, kont_inl])
    (bot_le _)
```

The three tools divide the work. The unfolding equation, with induction on a measure, proves that
a loop ends. The prefixed-point rule gives an upper bound of a loop. Fixpoint induction proves an
admissible property, such as "every result satisfies `Q`". The
{ref "iteration-layer"}[iteration layer] proves equations between loops with the last two:
{name}`FVM.iter_eq_of_cross`, for instance, applies the prefixed-point rule in both directions.

# What FVM asks of a monad
%%%
tag := "base-layer-what-fvm-asks-of-a-monad"
%%%

The loop operator exists in every monad with {name}`CCPO` and {name}`MonoBind`, the two type
classes of Lean's core that `partial_fixpoint` asks for
({ref "background-order-and-fixpoints"}[Order and fixpoints]).

This layer adds one type class, {name}`FVM.BindAdm`: for every continuation `k` and every
computation `c`, the property `x >>= k ⊑ c` of `x` is admissible. A proof often bounds a loop
followed by more code, `iter step s >>= k ⊑ c`, and proves the bound by fixpoint induction on the
loop; fixpoint induction asks the property to be admissible.

Monotonicity does not give that. Take a chain whose every element `x` has `x >>= k ⊑ c`, and its
supremum `x̂`. Monotonicity places each `x >>= k` below `x̂ >>= k`: it bounds `x̂ >>= k` from
below, while the property asks for a bound from above, by `c`.

The laws that compose a loop with the code after it need the type class, and so do both inductions
of the theorem that the machine equals the big step. For a loop, the type class gives the property
that fixpoint induction asks, at every loop state:

```lean
example [BindAdm m] {β : Type} (k : R → m β) (c : S → m β) :
    admissible (fun X : S → m R => ∀ s, X s >>= k ⊑ c s) :=
  admissible_pi _ fun s => adm_at s (BindAdm.adm k (c s))
```

FVM asks for this one fact rather than for _continuity_, the property that `>>=` preserves the
suprema of chains, from which it follows. Lean builds its least fixpoint without continuity, so this
layer asks only for the one further fact that its proofs use.

{name}`Option` has the three type classes, and so does every monad built from {name}`ExceptT`,
{name}`StateT` and {name}`ReaderT` over it, by instance search. The higher layers ask a few more
type classes of a monad; the table of
{ref "background-what-each-layer-needs"}[What each layer needs] lists them all, with the modules
that give each base its instances. A monad without a bottom for divergence does not fit. Lean
orders {name}`Id` and {name}`Except` only for tail recursion, through the type class
{name}`MonadTail`: their least element is an arbitrary value, not a run that never ends, and
{name}`MonoBind` has no instance for them. So {name}`FVM.iter` cannot be used there.

# Changing the monad under a loop
%%%
tag := "base-layer-changing-the-monad-under-a-loop"
%%%

A theorem about loops in one monad is sometimes needed in another. A language that makes internal
choices reads its oracle from a reader around the rest of its monad
({ref "ideas-what-the-effects-and-choice-layers-add"}[What the effects and choice layers
add]), while the machine layer states its theorems without a reader. Fixing the reader's value maps
one monad to the other ({ref "machine-layer-fixing-the-reader"}[Fixing the reader]), and the
theorems transfer if that map commutes with loops.

A _monad morphism_ `φ` maps the computations of a monad `m` to those of a monad `n`, and sends
{name}`pure` to {name}`pure` and `>>=` to `>>=`. An _iteration morphism_, {name}`FVM.IterMorph`, is
a monad morphism for which `φ x ⊑ y` is admissible in `x`. It commutes with every loop: the image of
a loop is the loop of the images of its steps. Fixpoint induction proves one half, the
prefixed-point rule the other. Running a reader at a fixed value `r` is an iteration morphism
({name}`ReaderT.run_iterMorph`), so a loop commutes with it:

```lean
variable {n : Type → Type} [Monad n] [∀ α, CCPO (n α)] [MonoBind n]

example {φ : ∀ α, m α → n α} (h : IterMorph φ) (step : S → m (S ⊕ R)) (s : S) :
    φ R (iter step s) = iter (fun s => φ _ (step s)) s :=
  h.map_iter step s

example (step : S → ReaderT ρ m (S ⊕ R)) (r : ρ) (s : S) :
    (iter step s).run r = iter (fun s => (step s).run r) s :=
  _root_.ReaderT.run_iter step r s
```

Iteration morphisms lift through the three transformers. The machine layer maps a whole frame
semantics by one, and its machine and big step with it
({ref "machine-layer-fvmmachinemorph"}[FVM.Core.Machine.Morph]). FVM uses three iteration morphisms:
fixing a reader; a change of base, the erasure of the trace base to the log base, which forgets
the events of a run that never ends ({ref "bases-erasure-to-the-log-base"}[Erasure to the log
base]); and the map of a run's events, with which the pool tags each thread's events
({ref "bases-fvmtracemap"}[`FVM.Core.Trace.Map`]). The effects layer uses the first two on its monad
({ref "bases-one-theorem-on-four-monads"}[One theorem on four monads];
{ref "effects-layer-the-monad-logm-and-the-erasure"}[The monad `LogM` and the erasure]).

# Recursion through a loop
%%%
tag := "base-layer-recursion-through-a-loop"
%%%

A function may call itself inside the step of a loop, as the big-step call of the
{ref "machine-layer"}[machine layer] does. `partial_fixpoint` accepts a recursive definition only
when it can show that the body is monotone in the recursive call. Its automation sees through
`>>=`, `if` and `match`, not through {name}`FVM.iter`, so FVM registers the missing fact,
{name}`FVM.monotone_iter`: a step that is monotone in the recursive call gives a loop that is
monotone in it, the form that `partial_fixpoint` asks for.

Here `callLoop c` runs a loop from the state `start c`. Each step runs `next s`, which either
requests a call `c'` (`.inl c'`) or gives the step's control decision `d` itself (`.inr d`). After
a call, `resume s` turns its result into the step's control decision:

```lean
variable {C : Type} (start : C → S) (next : S → m (C ⊕ (S ⊕ R)))
  (resume : S → R → m (S ⊕ R))

def callLoop (c : C) : m R :=
  iter (fun s => next s >>= fun
    | .inl c' => callLoop c' >>= resume s
    | .inr d => pure d) (start c)
partial_fixpoint
```

The recursive call `callLoop c'` sits inside the step that {name}`FVM.iter` repeats, so the
definition is accepted through {name}`FVM.monotone_iter`.

Lean generates the unfolding equation {name}`callLoop.eq_1` and the fixpoint induction principle
{name}`callLoop.fixpoint_induct`, with which the {ref "logic-layer"}[program-logic layer] proves
contracts of recursive functions. In this layer and the next, more registered facts accept a
recursive call: under {name}`withReader`, which changes the reader value (this layer's
{ref "base-layer-fvmitermorph"}[FVM.Core.IterMorph]), and under {name}`tryCatch` with a fixed error
handler (the iteration layer's
{ref "iteration-layer-fvmiterationcombinators"}[FVM.Core.Iteration.Combinators]). Higher layers
register their own, such as the program-logic layer's for control-flow graphs
({ref "logic-layer-contracts-of-recursive-functions"}[Contracts of recursive functions]).

# Reference
%%%
tag := "base-layer-reference"
%%%

## `FVM.Core.Order`
%%%
tag := "base-layer-fvmorder"
%%%

The type classes of monads beyond core's {name}`CCPO` and {name}`MonoBind`.

- {name}`FVM.BindAdm` is needed wherever fixpoint induction meets a least fixpoint to the left of a
  bind: composing a loop with what follows it, nesting loops, and both inductions of the theorem
  that the machine equals the big step. Every monad built from {name}`ExceptT`, {name}`StateT` and
  {name}`ReaderT` over {name}`Option` has it by instance search.
- {name}`FVM.instMonoBindExceptTCCPO` adds no second order: it is core's instance, stated over the
  order that unification finds.

Worked example: `FVM.Tests.Core.Iteration.Laws` instantiates the laws at
`ExceptT String (StateT (List Nat) Option)`, where instance search finds every type class, and
checks that {name}`FVM.BindAdm` and {name}`MonoBind` resolve with a {name}`ReaderT` around it.

{docstring FVM.BindAdm}

{docstring FVM.instMonoBindExceptTCCPO}

## `FVM.Core.Iter`
%%%
tag := "base-layer-fvmiter"
%%%

The loop operator and its basic facts. Every higher layer builds on it.

- {name}`FVM.kont_inl` and {name}`FVM.kont_inr` are the `@[simp]` equations of {name}`FVM.kont`.
- {name}`FVM.adm_at` turns an admissibility fact about one run into one about the whole loop,
  `fun s => …`.
- {name}`FVM.callBig` is accepted by `partial_fixpoint` through {name}`FVM.monotone_iter` (with
  {name}`FVM.monotone_bigStep`), and {name}`FVM.monotone_runBM` is built on it.

Worked examples: the runs of {name}`FVM.iter` in `FVM.Tests.Core.Iteration.Laws` and
`FVM.Tests.Core.Iteration.Fuel`, and recursion through {name}`FVM.iter` in
`FVM.Tests.Core.Logic.Calls`.

{docstring FVM.iter}

{docstring FVM.kont}

{docstring FVM.iter_unfold}

{docstring FVM.iter.fixpoint_induct}

{docstring FVM.iter_le_of_prefixed}

{docstring FVM.iter_mono_step}

{docstring FVM.adm_at}

{docstring FVM.monotone_iter}

## `FVM.Core.IterMorph`
%%%
tag := "base-layer-fvmitermorph"
%%%

Changing the monad under {name}`FVM.iter`, and invariants of {name}`FVM.iter`.

- {name}`FVM.IterMorph.readerT`, {name}`FVM.IterMorph.exceptT` and {name}`FVM.IterMorph.stateT`
  compose, so a morphism lifts through any monad built from the three transformers.
- {name}`FVM.iter_closed` gives an invariant of every loop at once; the trace layer uses it for
  traces without gaps ({name}`FVM.T.iter_gapFree`).

Worked example: `FVM.Tests.Core.IterMorph`. It fixes a reader value under {name}`FVM.iter`, composes
the lifts, proves an invariant of every loop by {name}`FVM.iter_closed`, shows a property false at
the bottom is not admissible, and defines a recursive function under {name}`withReader`.

{docstring FVM.IterMorph}

{docstring FVM.IterMorph.map_iter}

{docstring FVM.IterMorph.readerT}

{docstring FVM.IterMorph.exceptT}

{docstring FVM.IterMorph.stateT}

{docstring ReaderT.run_iterMorph}

{docstring ReaderT.run_iter}

{docstring FVM.iter_closed}

{docstring FVM.not_admissible_of_not_bot}

{docstring FVM.monotone_withReader}

## Using the base layer
%%%
tag := "base-layer-using-the-base-layer"
%%%

- *Write a loop* as a step function and apply {name}`FVM.iter`. The step returns
  `.inl (next state)` or `.inr result`.
- *Prove an equation between loops* with the iteration laws (`FVM.Core.Iteration.Laws`, see
  {ref "iteration-layer"}[iteration]). For a new law, prove `⊑` both ways: the prefixed-point rule
  ({name}`FVM.iter_le_of_prefixed`) for one direction, fixpoint induction
  ({name}`FVM.iter.fixpoint_induct`) for the other, with {name}`FVM.adm_at` and {name}`FVM.BindAdm`
  for the admissibility of its property.
- *Prove a property of a loop.* If it is admissible, use fixpoint induction, or
  {name}`FVM.iter_closed` when it is closed under {name}`pure` and bind. If the bottom violates it
  (termination, or a total triple whose precondition holds somewhere), it is not admissible
  ({name}`FVM.not_admissible_of_not_bot`): use a measure, for example {name}`FVM.iter_total`
  ({ref "logic-layer-fvmlogicfloyd"}[logic]).
- *Remove a reader* from a statement with {name}`ReaderT.run_iter`, and move any other monad
  morphism under a loop with {name}`FVM.IterMorph.map_iter`.

```lean -show
end Base
```
