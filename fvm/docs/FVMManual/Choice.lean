import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The choice layer" =>
%%%
tag := "choice-layer"
%%%

A language's definition leaves some choices open: which of several values an operation returns,
where a new memory block is placed, which of two computations runs. The effects layer resolves each
by an oracle's answer, a natural number read at a counter that the state keeps: one oracle resolves
the internal choices, and the other gives the answers from outside the program, which both
programs of a refinement share ({ref "effects-layer"}[The effects layer]). Two things are still
missing. A proof must say that a program is correct for every value a choice may
take, not for every number an oracle may answer. And a compiler, or any transformation, must know
when one program may replace another: when every behaviour of the new one is allowed by the old
one, although each resolves its choices its own way. The choice layer gives both, in four parts:

- *Decoders.* A command for each _decoder_, a map from an oracle's answer to a value, and two that
  choose among computations.
- *Specifications over the allowed values.* A triple for each command, which covers every way the
  choice may go. `vcgen` applies those of FVM's decoders, a proof the others.
- *Refinement.* A program, the _target_, refines another, the _source_, when it shows only
  behaviours that the source may show, up to relations on values and on states. The target may
  then replace the source.
- *Congruence.* Given one condition on the source, refinement is closed under the ways programs
  compose, which follow the {ref "fvm"}[pipeline]: bind, the loop operator, and calls, the last two
  in lockstep, one step of the source for each step of the target.

The decoders and their commands work over any base; their specifications over the allowed values,
and refinement, are stated on the semantic monad {name FVM.SemM}`SemM` of the effects layer. The
layer adds no type class. The {ref "choice-layer-reference"}[reference] lists every module.

```lean -show
namespace ChoiceLayer
```

```lean
open Lean.Order Std.WP FVM

variable {ε σ E α β : Type} [HasTicks σ]
```

# Decoders
%%%
tag := "choice-layer-decoders"
%%%

{name FVM.choose}`choose` returns an oracle's answer at its counter
({ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index]). Every other command
of FVM that reads an oracle equals {name FVM.choose}`choose` followed by a decoder, or by a branch
on the answer that picks the computation to run.

## Decoded choices
%%%
tag := "choice-layer-decoded-choices"
%%%

A _decoded choice_ reads an oracle, and maps its answer to a value of the choice by a decoder
`dec : Nat → α`. An oracle answers with a natural number whatever the choice, so that one pair of
oracles serves choices of every type. The _allowed set_ of a choice is the set of values that it
may take.

`decode k dec` ({name}`FVM.decode`) reads the oracle of kind `k` and decodes its answer. It equals
the decoder mapped over `choose k` ({name}`FVM.decode_eq_map`):

```lean -show
section Decode
```

```lean
variable {m : Type → Type} [Monad m] [LawfulMonad m]

example (k : ChoiceKind) (dec : Nat → α) :
    (decode k dec : ReaderT Orc (ExceptT ε (StateT σ m)) α) = dec <$> choose k :=
  decode_eq_map k dec
```

```lean -show
end Decode
```

FVM gives six decoders, five of them with a command of their own; the last two decode into ranges,
bounds included:

:::table +header
*
  * allowed set
  * decoder
  * command
  * the answer `a` decodes to
*
  * one of `n` values, `Fin n`, for `0 < n`
  * {name}`FVM.decFin`
  * {name}`FVM.chooseFin`
  * `a % n`
*
  * a boolean
  * {name}`FVM.decBool`
  * {name}`FVM.chooseBool`
  * `true` when `a` is odd
*
  * any bit vector of width `w`
  * {name}`FVM.decBV`
  * {name}`FVM.chooseBV`
  * `a` modulo `2 ^ w`
*
  * an element of a non-empty list `d :: ds` of candidates, `d` the default
  * {name}`FVM.decList`
  * `decode k (decList d ds)`
  * the entry at `a % (ds.length + 1)`, so `d` at `0`
*
  * the range `[0, hi]`
  * {name}`FVM.decLe`
  * {name}`FVM.chooseLe`
  * `a % (hi + 1)`
*
  * the range `[lo, hi]`, for `lo ≤ hi`
  * {name}`FVM.decGe`
  * {name}`FVM.chooseGe`
  * `lo + a % (hi - lo + 1)`
:::

Every answer lands in the set, for {name}`FVM.decGe` when `lo ≤ hi` ({name}`FVM.decGe_range`).
When `lo > hi`, the range is empty, and {name}`FVM.decGe` gives `lo` whatever the answer.

A _choice among computations_ branches on the answer instead of returning a decoded value:
`either k x y` ({name}`FVM.either`) runs `x` or `y`, and {name FVM.chooseDef}`chooseDef` runs one of
a non-empty list of definitions that a language treats as interchangeable, such as the definitions
of one function in several compilation units, any of which the language lets a call run. All these
commands work over any base, and read either kind of oracle.

## Soundness and completeness of a decoder
%%%
tag := "choice-layer-soundness-and-completeness-of-a-decoder"
%%%

Two properties make a decoder faithful to its allowed set. A decoder is:

- _sound_ for the set when it _lands in_ it: every answer decodes to an allowed value;
- _complete_ when it is _onto_ the set: every allowed value is the decoding of some answer.

These two words belong to a decoder and its specification, not to a budget
({ref "machine-layer-budget-soundness-and-completeness"}[Budget soundness and completeness]).

A _specification over the allowed values_ is a triple whose precondition asks the postcondition of
every allowed value, after the counter advances. A sound decoder, complete or not, makes it sound:
what holds of every allowed value holds of the decoded answer, at every oracle
({name}`FVM.decode_spec`):

```lean
example (k : ChoiceKind) (dec : Nat → α) (Allowed : α → Prop) (hin : ∀ n, Allowed (dec n))
    (post : α → SemM.Assn σ E) (Q : SemM.EPost ε σ E) :
    Triple (decode k dec : SemM ε σ E α)
      (fun o s h => ∀ v, Allowed v → post v o (HasTicks.bump s k) h) post Q :=
  decode_spec k dec Allowed hin post Q
```

Completeness keeps the model faithful: each allowed value is taken under some oracle. For a
postcondition that does not read the oracles, the precondition over the allowed values then asks no
more than correctness from the state at every oracle ({name}`FVM.decode_complete_wp`). From a given
state, some oracle gives each answer at the counter, so the postcondition holds of the decoding of
every answer; a complete decoder carries it to every allowed value ({name}`FVM.decode_complete`).

The restriction matters: a postcondition that reads the oracles can name the answer that the choice
read, and so hold at every oracle of the value decoded there, without holding of the other allowed
values.

A decoder that is not complete silently shrinks the set: a proof at every oracle then says nothing
about a value that the decoder never reaches, and a refinement cannot resolve a source's choice to
that value.

*Limits.* Over an empty allowed set, the precondition holds whatever the postcondition, `False`
included, so the specification proves anything ({name}`FVM.empty_allowed_vacuous`). A sound decoder
shows that the set is not empty ({name}`FVM.allowed_nonempty`). A language whose allowed set is
computed, and may be empty, raises an outcome when it is empty instead of decoding
({ref "choice-layer-partial-decoders"}[Partial decoders]).

## Partial decoders
%%%
tag := "choice-layer-partial-decoders"
%%%

Some allowed sets are computed from the state when the choice is made, and may be empty: the
addresses that a new memory block may take, given those already placed, for instance. A decoder
cannot land in an empty set, so such a choice has a _partial decoder_ `dec : Nat → Option α`,
whose {name Option.none}`none` stands for the empty case. The semantics turns that case into an
outcome: an allocation that finds no address runs out of memory. {name}`FVM.PartialDecoder` asks
three things of `dec` and the allowed set `Allowed`:

- it lands in the set: every value it returns is allowed
  ({name FVM.PartialDecoder.spec}`spec`);
- it is onto the set: every allowed value is returned for some answer
  ({name FVM.PartialDecoder.complete}`complete`);
- it fails exactly: it returns {name Option.none}`none` only when no value is allowed
  ({name FVM.PartialDecoder.none_empty}`none_empty`).

So an answer decodes to a value exactly when some value is allowed, and the outcome of the empty
case is never raised while a value was allowed:

```lean
example {dec : Nat → Option α} {Allowed : α → Prop} (h : PartialDecoder dec Allowed) (n : Nat) :
    (dec n).isSome ↔ ∃ x, Allowed x :=
  h.isSome_iff n
```

As for a decoder, a property of every allowed value holds of every decoded value
({name}`FVM.PartialDecoder.forall_of_allowed`), and a property of every decoded value holds of
every allowed value ({name}`FVM.PartialDecoder.allowed_of_forall`).

*Design.* The empty case stays apart from the values. A decoder with a default value for the empty
set would land outside it, and a decoder onto a set made non-empty by force would claim a value
where there is none. The module imports nothing, so that a language states its partial decoders
without the effects layer. FVM gives no command for them: the language reads the answer with
{name FVM.choose}`choose`, and raises its outcome on {name Option.none}`none`.

# Specifications over the allowed values
%%%
tag := "choice-layer-specifications-over-the-allowed-values"
%%%

A program proved with the triples below is correct whichever allowed value each decoded choice
takes, and whichever computation each choice among computations runs:

:::table +header
*
  * command
  * triple
  * applied by
*
  * {name}`FVM.chooseBool`, {name}`FVM.chooseFin`, {name}`FVM.chooseBV`, {name}`FVM.chooseLe`,
    {name}`FVM.chooseGe`
  * {name}`FVM.chooseBool_spec`, {name}`FVM.chooseFin_spec`, {name}`FVM.chooseBV_spec`,
    {name}`FVM.chooseLe_spec`, {name}`FVM.chooseGe_spec` (which asks `lo ≤ hi`)
  * `vcgen`, for which they are registered
*
  * `decode k dec`, with a decoder of the language's own
  * {name}`FVM.decode_spec`
  * a proof; or the language derives from it a triple for its own command, and registers that
*
  * `either k x y`
  * {name}`FVM.either_spec`
  * a proof
*
  * {name FVM.chooseDef}`chooseDef`
  * {name}`FVM.chooseDef_spec`
  * a proof
:::

With the registered triples, verification conditions quantify over values, not over oracles. Each
is derived from {name}`FVM.decode_spec`, as a language derives its own: {name}`FVM.chooseLe_spec`
is {name}`FVM.decode_spec` for {name}`FVM.decLe` and the range `[0, hi]`.

`either k x y` meets a specification when both branches do, under the conjunction of their
preconditions ({name}`FVM.either_spec`); {name FVM.chooseDef}`chooseDef` when every definition
does, under one precondition for all, since the list may have any length
({name}`FVM.chooseDef_spec`). Both take these preconditions after the counter advances. That loses
nothing: a definition is also correct under a stronger precondition than its own, such as the
conjunction of all of theirs.

# Refinement
%%%
tag := "choice-layer-refinement"
%%%

This part defines refinement, relates it to inclusion of behaviour sets, carries triples along it,
and says how much a refinement says.

## Matching runs
%%%
tag := "choice-layer-matching-runs"
%%%

`RefinedBy U Rv Rs src tgt` ({name}`FVM.SemM.RefinedBy`) says that the target `tgt` refines the
source `src`, the program that it may replace. Its parameters:

:::table +header
*
  * parameter
  * what it is
*
  * `U : ε → Prop`
  * the class of outcomes that the refinement reads as any behaviour
    ({ref "choice-layer-outcomes-read-as-any-behaviour"}[Outcomes read as any behaviour])
*
  * `Rv : α → β → Prop`
  * a relation from the source's values to the target's
*
  * `Rs : σ → σ → Prop`
  * a relation from source states to target states; a transformation that changes how the state is
    laid out relates the two layouts within one `σ`
*
  * `src : SemM ε σ E α`
  * the source
*
  * `tgt : SemM ε σ E β`
  * the target
:::

The source and the target share the outcome type `ε`, the state type `σ` and the event type `E`;
only their value types may differ.

Its quantifiers, in order:

1. every environment oracle `env`, which both programs read;
2. every pair of start states `ss` and `st` related by `Rs`;
3. every internal oracle `i` of the target, a resolution of its internal choices;
4. some internal oracle `i'` of the source, under which the source's run _admits_ the target's run
   ({name}`FVM.SemM.Admits`): it reaches an outcome of the class `U`, or it _matches_ the target's
   run.

```lean
variable {U : ε → Prop}

example (Rv : α → β → Prop) (Rs : σ → σ → Prop) (src : SemM ε σ E α) (tgt : SemM ε σ E β) :
    SemM.RefinedBy U Rv Rs src tgt ↔ ∀ env ss st, Rs ss st → ∀ i, ∃ i',
      SemM.Admits U Rv Rs (src.run ⟨i', env⟩ ss) (tgt.run ⟨i, env⟩ st) :=
  Iff.rfl
```

A run, at fixed oracles and start state, is a value of {name}`FVM.SemM.Res` `ε σ E α`, that is
`T E (Except ε α × σ)` ({ref "effects-layer-four-effects-in-one-monad"}[Four effects in one
monad]). Two runs _match_ ({name}`FVM.SemM.Match`) when:

- both halted, with the same events, either the same outcome on both or values related by `Rv`,
  and final states related by `Rs`; or
- neither ends, and their streams are equal.

So two matching runs both halt or both never end, and a target run that never ends emits exactly
the events of the source run, finitely or infinitely many.

Refinement is transitive ({name}`FVM.SemM.refines_trans`), with side conditions on the relations
only: the composite's relations contain the composites of the two refinements' relations, and two
start states related by the composite's state relation have a middle state related to each.

## Two oracles in a refinement
%%%
tag := "choice-layer-two-oracles-in-a-refinement"
%%%

A refinement shares the environment oracle, so that both programs receive the same environment
answers ({ref "effects-layer-internal-choices-and-environment-answers"}[Internal choices and
environment answers]), and lets the internal oracle differ: the source may resolve its internal
choices in any way that matches the target's run.

Refinement asks nothing of `Rs`. But the oracles are read at the counters in the state, so an `Rs`
meant to share the environment answers relates only states with the same environment counter. The
internal counters may differ: they are the bookkeeping of the internal oracle, not an observation.
The generic relation is `IntEqv` ({name}`FVM.SemM.IntEqv`): states equal up to the internal
counter. With `IntEqv` and equality on values, an internal choice resolved to a constant refines
the choice: the source picks the internal oracle that answers 7.

```lean
example : SemM.RefinedBy U Eq SemM.IntEqv (chooseInt : SemM ε σ E Nat) (pure 7) :=
  fun _ _ _ hst _ => ⟨fun _ => 7, .inr ⟨rfl, rfl, SemM.intEqv_bump_int_left.mpr hst⟩⟩
```

An environment answer fixed to a constant does not: the test module `FVM.Tests.Core.Choice.Refine`
shows that `pure 7` does not refine `chooseEnv`, since under the environment oracle that answers 0
the source returns 0 whatever its internal oracle.

*Design.* With a single oracle for internal choices and environment answers, the source could pick
the environment answer that suits it, and a target that fixes that answer to a constant would
refine it.

*Limits.* The environment oracle is fixed for the whole run, so a refinement does not see when an
answer is read relative to the events: a target that reads an answer before an event that the
source emits before reading it has the same run at every oracle, and refines the source. A
language whose environment answers react to what the program emitted, such as replies to prompts,
should read each answer right after the event that requests it, as the result of a call follows
the call, so that matching events keep the reads in step.

## Outcomes read as any behaviour
%%%
tag := "choice-layer-outcomes-read-as-any-behaviour"
%%%

A source run that ends with an outcome of the class `U` admits every target run: the any-behaviour
reading of {ref "machine-layer-time-travel"}[Time travel], with `U` in the role of `isUB` there, the
predicate on outcomes that picks the class. As there, the reading sits in the relation, not in the
monad, which reads these outcomes as ordinary ones. On runs, `SemM.isUB U r` ({name}`FVM.SemM.isUB`)
says that `r` ends with an outcome of the class, what {name}`FVM.SemM.ReachesUB` says of the
program ({name}`FVM.SemM.reachesUB_iff_isUB`).

The _behaviour set_ `Beh U x env s` ({name}`FVM.SemM.Beh`) is, like {name}`FVM.SemM.behAny`, the set
of behaviours of `x` in this reading, under the environment oracle `env` and from the state `s`
({ref "effects-layer-time-travel-at-every-oracle"}[Time travel at every environment oracle]). It
forgets the final internal counter of each halted run, set to 0 ({name}`FVM.SemM.obs`), since a
refinement lets the internal counters differ.

With equality on values and {name FVM.SemM.IntEqv}`IntEqv` on states, the target's behaviours are
among the source's
({name}`FVM.SemM.beh_of_refines`). The converse holds for a relocatable source
({name}`FVM.SemM.refines_of_beh`): inclusion compares runs from one start state, and relocation
lets the source re-align its internal oracle to a start state with another internal counter
({ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source]).

## Safety along a refinement
%%%
tag := "choice-layer-safety-along-a-refinement"
%%%

A triple proved on the source gives a triple of every target that refines it
({name}`FVM.SemM.triple_of_refines`). In this chapter, _safety_ is what a triple proves when its
outcome postcondition excludes the class `U`: no run ends with an outcome of the class, and every
run meets the postconditions of the triple.

The target's triple keeps the precondition and the outcome postcondition, and carries the
postcondition along `Rv` and `Rs`. It keeps the divergence postcondition too, whichever it is,
since a target that never ends has the stream of a source run, which the source's triple covers.
The side conditions, as the theorem names them:

:::table +header
*
  * name
  * side condition
  * why
*
  * `hub`
  * the outcome postcondition excludes the class `U`
  * a source run that reaches the class admits any target run
*
  * `hstart`
  * every target start state that meets the precondition has an `Rs`-related source start state
    that meets it under every internal oracle; with a reflexive `Rs`, this holds when the
    precondition does not read the internal oracle
  * the refinement, not the proof, picks the source's resolution, and the source's triple covers
    only the resolutions under which the precondition holds; the precondition may read the oracles
*
  * `hpost`
  * the source's postcondition implies the target's, for values related by `Rv` and states by
    `Rs`, under the shared environment oracle and any two internal oracles
  * the source's holds under the resolution that the refinement picks; the target's must hold
    under the target's own
*
  * `heu`
  * the outcome postcondition, which does not read the oracles, carries along `Rs`
  * a target's outcome is matched by the same source outcome, in a state related by `Rs`
:::

```lean
example {Rv : α → β → Prop} {Rs : σ → σ → Prop} {src : SemM ε σ E α} {tgt : SemM ε σ E β}
    (h : SemM.RefinedBy U Rv Rs src tgt) {pre : SemM.Assn σ E} {post_s : α → SemM.Assn σ E}
    {post_t : β → SemM.Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    (hub : ∀ e s l, EU e s l → ¬ U e)
    (hstart : ∀ i env st l, pre ⟨i, env⟩ st l → ∃ ss, Rs ss st ∧ ∀ i', pre ⟨i', env⟩ ss l)
    (hpost : ∀ a b i i' env s s' l, Rv a b → Rs s s' → post_s a ⟨i', env⟩ s l →
      post_t b ⟨i, env⟩ s' l)
    (heu : ∀ e s s' l, Rs s s' → EU e s l → EU e s' l)
    (hsrc : Triple src pre post_s (EU, D)) : Triple tgt pre post_t (EU, D) :=
  SemM.triple_of_refines h hub hstart hpost heu hsrc
```

So, under these side conditions, a proof done once on a source covers every program that refines
it and, refinement being transitive, every chain of refinements with the same class `U`.

## The strength of a refinement
%%%
tag := "choice-layer-the-strength-of-a-refinement"
%%%

How much a refinement says depends on which runs a language's _semantics_, its model on FVM, sends
to the class `U`, compared with the language's _definition_, its reference description, which says
which runs have no defined behaviour. Every target refines a source that, from every start state and
under every environment oracle, reaches an outcome of the class under some resolution of its
internal choices:

```lean
example {Rv : α → β → Prop} {Rs : σ → σ → Prop} {src : SemM ε σ E α} {tgt : SemM ε σ E β}
    (h : ∀ env ss, ∃ i', SemM.isUB U (src.run ⟨i', env⟩ ss)) : SemM.RefinedBy U Rv Rs src tgt :=
  fun env ss _ _ _ => (h env ss).elim fun i' h' => ⟨i', .inl h'⟩
```

The test module `FVM.Tests.Core.Choice.Refine` shows it: every target, even one that emits an
unrelated event and never ends, refines a source that ends with an outcome of the class when its
internal choice answers 0. An outcome outside the class must be matched, unless the class is widened
to contain it.

A semantics is _sound for safety_ when a safety proof about it holds of the language. It may send
more runs to the class than the definition, or fewer:

:::table +header
*
  * the semantics sends to the class
  * for safety
  * for refinement
*
  * more runs than the definition
  * Sound: a proof shows that no run reaches the class, and so never relies on what those runs do.
  * Weak: it says nothing about a source that the semantics sends to the class, under some
    resolution, from every start state and every environment oracle. Checked against the
    definition, it can be unsound: a source run that the semantics sends to the class, but that
    the language defines, admits every target run, allowed by the definition or not.
*
  * fewer runs than the definition
  * Unsound: those runs get a behaviour that the language does not promise. A proof may rely on it,
    and so miss a failure that the language allows.
  * Sound against the definition, but strict: the target must match a source run that the language
    leaves undefined, so some transformations that the language allows are rejected.
:::

*Limits.* A source run that reaches the class admits a target run without the events that the
source emitted before its outcome, so a language whose definition keeps what a program showed
before an undefined operation gets a weaker refinement than its definition. Only environment
answers keep those events: under answers that end every run of the source before the outcome, the
source does not reach the class, and the target must match it.

Three limits make a refinement harder to get, rather than weak:

- One resolution of the source must match the whole run of the target at once, not each
  observation apart: a target that emits 1 and returns 1 does not refine a source that either
  emits 1 and returns 0, or emits 2 and returns 1, though each of its events and its value is
  shown by some run of the source.
- The congruence theorems relate loops and calls in lockstep only
  ({ref "choice-layer-refinement-through-loops"}[Refinement through loops],
  {ref "choice-layer-refinement-through-calls"}[Refinement through calls]).
- Only an outcome is read as any behaviour, never a divergence: a source run that loops for ever
  is matched only by a target run that diverges with the same events. So no refinement removes an
  empty loop that never ends, even where the language's definition makes such a loop undefined.

# Congruence
%%%
tag := "choice-layer-congruence"
%%%

Three theorems carry refinement through the ways programs compose: under one condition on the
source, a target whose parts refine the parts of a source refines the source.

- Bind ({name}`FVM.SemM.refines_bind`): the first parts refine, and the continuations at the values
  that the first refinement relates.
- The loop operator ({name}`FVM.SemM.refines_iter`): the steps refine, from related loop states.
- Calls ({name}`FVM.SemM.refines_callBig`): the primitives of the frame semantics refine.

Loops and calls are refined in _lockstep_: each iteration of the target loop matches one iteration
of the source loop, and each call, return and frame's step of the target matches one of the source.
The condition is that the source's parts be relocatable, which the next section defines.

## The side condition on the source
%%%
tag := "choice-layer-the-side-condition-on-the-source"
%%%

The congruence theorems build the source's resolution of a whole program from the resolutions that
the refinements of its parts pick, each on its own range of indices of the internal oracle. Each
part must then run under the assembled resolution as it ran under its own. The condition that
makes it so is relocation.

A run _consumes_ the internal indices from its start counter up to its final counter: one for each
internal choice it takes, when it changes the counters only through {name FVM.choose}`choose`. A
program is _relocatable_ ({name}`FVM.SemM.Reloc`) when its run depends on the internal oracle and
counter only through the answers at the indices it consumes, wherever they lie. Precisely, a run
that halts ends with its internal counter at or after its start counter, and, run again with the
internal counter set to any `t` and the consumed answers moved to start at `t`, halts with the same
events, value or outcome and final state, except that its internal counter advances by as much. A
run that never ends keeps its stream when all the answers from its start counter on are so moved.
The environment oracle and its counter stay as they are.

Returning a value, throwing, emitting and FVM's choice commands are relocatable, a choice among
computations when they are, and so is every bind, loop and call built from relocatable parts.
Relocation can break where a program reads the oracles themselves, through
{name MonadReader.read}`read` rather than {name FVM.choose}`choose`, or where a value or a new state
depends on or changes the internal counter, as a {name MonadState.get}`get` of the whole state does
({ref "choice-layer-relocatable-commands"}[Relocatable commands]). A language proves relocation of
its definitions by one walk of their bodies ({ref "effects-layer-the-closure-kit"}[The closure
kit]); a choice among computations, a loop of {name FVM.iter}`iter`, a loop over an array and a call
take their lemmas by hand, and a handler has none.

Relocation also makes refinement reflexive, for a reflexive relation on values and on states equal
up to the internal counter ({name}`FVM.SemM.refines_refl`). Without it, reflexivity can fail:
{name FVM.SemM.readTick}`readTick`, which returns the internal counter, is not relocatable, and from
two states that differ only in that counter it does not refine itself
({name}`FVM.SemM.not_refl_readTick`). Relocation also lets the source re-align its internal oracle
when a transformation removes an unused internal choice, which shifts every later internal index
({name}`FVM.SemM.Reloc.match_shift`).

*Design.* The congruence theorems need relocation only to the same counter, with the final counter
at or after the start one; reflexivity and re-alignment need another counter. The theorems ask the
whole condition so that one property, kept by bind, loops and calls, serves all of them. The
target's resolution is never assembled, so the target needs no condition.

*Limits.* Environment answers cannot be re-aligned, since both programs read the same environment
oracle. Two environment answers in the other order, or one unused answer more or fewer, give no
refinement in general, as the test module `FVM.Tests.Core.Choice.Refine` shows.

## Refinement through bind
%%%
tag := "choice-layer-refinement-through-bind"
%%%

`tgt >>= g` refines `src >>= f` when `src` and every `f a` are relocatable, `tgt` refines `src`, and
`g b` refines `f a` at every pair of values `a`, `b` that the first refinement relates
({name}`FVM.SemM.refines_bind`):

```lean
example {γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {Rs : σ → σ → Prop}
    {src : SemM ε σ E α} {tgt : SemM ε σ E β} {f : α → SemM ε σ E γ} {g : β → SemM ε σ E δ}
    (hs : SemM.Reloc src) (hf : ∀ a, SemM.Reloc (f a)) (h₁ : SemM.RefinedBy U Rv Rs src tgt)
    (h₂ : ∀ a b, Rv a b → SemM.RefinedBy U Rw Rs (f a) (g b)) :
    SemM.RefinedBy U Rw Rs (src >>= f) (tgt >>= g) :=
  SemM.refines_bind hs hf h₁ h₂
```

The proof _splices_ the source's two resolutions at the source's internal counter where the first
part ends ({name}`FVM.SemM.splice`). Each part, being relocatable, runs under the spliced resolution
as under its own: the first depends only on the answers before the splice, the continuation only on
those from it on.

## Refinement through loops
%%%
tag := "choice-layer-refinement-through-loops"
%%%

The target loop refines the source loop, from related loop states, when the source's step is
relocatable and, from every pair of related loop states, the target's step refines the source's
({name}`FVM.SemM.refines_iter`). The steps' values are related by {name}`FVM.SemM.SumRel`: both
continue with related loop states, or both leave with related results. The two loops go round in
lockstep, one source iteration for each target iteration:

```lean
example {S S' R R' : Type} {RL : S → S' → Prop} {Rv : R → R' → Prop} {Rs : σ → σ → Prop}
    {stepS : S → SemM ε σ E (S ⊕ R)} {stepT : S' → SemM ε σ E (S' ⊕ R')}
    (hstepS : ∀ a, SemM.Reloc (stepS a))
    (hstep : ∀ a b, RL a b → SemM.RefinedBy U (SemM.SumRel RL Rv) Rs (stepS a) (stepT b)) :
    ∀ a b, RL a b → SemM.RefinedBy U Rv Rs (iter stepS a) (iter stepT b) :=
  SemM.refines_iter hstepS hstep
```

*Limits.* Lockstep only: a loop whose body a transformation repeats, so that one target iteration
does the work of several source iterations or the converse, is not covered. A loop that a
transformation rotates is first reshaped by the rolling rule
({ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code]). Within one
iteration, the two may take different numbers of internal choices, in a different order; their
environment answers must, in general, agree in number and order
({ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index]).

The proof cannot apply fixpoint induction ({ref "background-fixpoint-induction"}[Fixpoint
induction]) to refinement directly. Fixpoint induction applies only to admissible properties, and a
refinement, which asks that a resolution of the source exist, is not admissible in general: along
the approximations of a loop, the resolution that works may change. Admissibility is unrelated to
{name}`FVM.SemM.Admits`, which relates two runs.

So the proof first fixes the source's resolution of the whole loop, built from the target's run
({name}`FVM.SemM.LockStep.loopOracle`): on the indices that the source consumes in each iteration,
it is the resolution that the refinement of the steps picks for that iteration. The lockstep run
({name}`FVM.SemM.LockStep.seqC`) marks out these indices. It takes both loops one iteration at a
time, the target under its own resolution and each source iteration under the one picked for it, and
never runs under the resolution being built, so the construction is not circular. Relocation shows
that each iteration runs the same under the assembled resolution. With that resolution fixed, only
universal quantifiers are left, and four fixpoint inductions prove the refinement, as the docstring
of {name}`FVM.SemM.refines_iter` lists.

## Refinement through calls
%%%
tag := "choice-layer-refinement-through-calls"
%%%

A _frame-wise refinement_ ({name}`FVM.SemM.FrameRefinedBy`) relates two frame semantics primitive by
primitive. The source's primitives are relocatable, and the target's refine them:

- {name FVM.FrameSem.init}`init`, for related calls, with related frames;
- {name FVM.FrameSem.fstep}`fstep`, for related frames, with values related by
  {name}`FVM.SemM.FrameStepRel`: both continue, with related frames; both return, with related
  results; or both request a call, with related calls and related suspended frames;
- {name FVM.FrameSem.resume}`resume`, for related frames and related results, with values related by
  {name}`FVM.SemM.SumRel`: both continue, with related frames, or both return related results.

Then the call of the target refines the call of the source, for related calls, through any depth of
recursion, mutual recursion included ({name}`FVM.SemM.refines_callBig`):

```lean
example {C Fr R C' Fr' R' : Type} {RC : C → C' → Prop} {RF : Fr → Fr' → Prop}
    {Rv : R → R' → Prop} {Rs : σ → σ → Prop} {Fs : FrameSem (SemM ε σ E) C Fr R}
    {Ft : FrameSem (SemM ε σ E) C' Fr' R'} (h : SemM.FrameRefinedBy RC RF Rv U Rs Fs Ft) (c : C)
    (c' : C') (hc : RC c c') : SemM.RefinedBy U Rv Rs (callBig Fs c) (callBig Ft c') :=
  SemM.refines_callBig h c c' hc
```

*Limits.* Calls are refined in lockstep: each frame's step, call and return of the target
corresponds to one of the source. A target that inlines a call, or adds one, is not covered. Within
one frame's step, the two may compute differently.

The proof needs no fixpoint argument of its own. The machine equals the big step
({ref "machine-layer-why-the-machine-equals-the-big-step"}[Why the machine equals the big step]), so
loop congruence applies to the two machines. {name}`FVM.SemM.MStateRel` relates their states: of the
same kind, with related calls, frames or results, and stacks of suspended frames related frame by
frame. Their steps refine by a case split ({name}`FVM.SemM.refines_mstep`).

```lean -show
end ChoiceLayer
```

# Reference
%%%
tag := "choice-layer-reference"
%%%

Modules `FVM.Core.Choice.*`, gathered by `FVM.Core.Choice`, one section each. Every section lists
its main declarations, then shows the docstrings of the most important ones.

## `FVM.Core.Choice.Decoders`
%%%
tag := "choice-layer-fvmchoicedecoders"
%%%

Decoders, decoded choices and the choices among computations, over any base, with the exact
triple of a decoded choice over any base that has a weakest precondition
({ref "choice-layer-decoded-choices"}[Decoded choices]).

- Decoders: {name}`FVM.decFin`, {name}`FVM.decBool`, {name}`FVM.decBV`, {name}`FVM.decList`,
  {name}`FVM.decLe`, {name}`FVM.decGe`; where each lands and that it is onto:
  {name}`FVM.decFin_surj`, {name}`FVM.decBool_surj`, {name}`FVM.decBV_surj`,
  {name}`FVM.decList_mem`, {name}`FVM.decList_surj`, {name}`FVM.decLe_le`, {name}`FVM.decLe_surj`,
  {name}`FVM.decGe_range`, {name}`FVM.decGe_surj`; and {name}`FVM.decList_zero`, the default at
  index 0.
- {name}`FVM.decode_complete` and {name}`FVM.allowed_nonempty`.
- {name}`FVM.decode`, with {name}`FVM.decode_id`, {name}`FVM.decode_eq_map`,
  {name}`FVM.decode_run` and {name}`FVM.decode_spec_exact`; the commands {name}`FVM.chooseBool`,
  {name}`FVM.chooseFin`, {name}`FVM.chooseBV`, {name}`FVM.chooseLe`, {name}`FVM.chooseGe`;
  {name}`FVM.either` and {name}`FVM.chooseDef`.

Tests: `FVM.Tests.Core.Choice.Decoders` decodes given answers, runs the commands at a given oracle
over a base without the semantic monad, and applies completeness.

{docstring FVM.decode}

{docstring FVM.decList}

{docstring FVM.decode_complete}

{docstring FVM.allowed_nonempty}

{docstring FVM.either}

{docstring FVM.chooseDef}

{docstring FVM.decode_spec_exact}

## `FVM.Core.Choice.DecoderSpecs`
%%%
tag := "choice-layer-fvmchoicedecoderspecs"
%%%

The specifications over the allowed values, on the semantic monad
({ref "choice-layer-specifications-over-the-allowed-values"}[Specifications over the allowed
values]).

- {name}`FVM.decode_spec`, applied by a proof.
- Registered for `vcgen`: {name}`FVM.chooseBool_spec`, {name}`FVM.chooseFin_spec`,
  {name}`FVM.chooseBV_spec`, {name}`FVM.chooseLe_spec`, {name}`FVM.chooseGe_spec`.
- {name}`FVM.either_spec` and {name}`FVM.chooseDef_spec`, applied by a proof;
  {name}`FVM.decode_complete_wp` and {name}`FVM.empty_allowed_vacuous`.

Tests: `FVM.Tests.Core.Choice.DecoderSpecs` applies the triples through `vcgen` and directly.

{docstring FVM.decode_spec}

{docstring FVM.chooseLe_spec}

{docstring FVM.either_spec}

{docstring FVM.chooseDef_spec}

{docstring FVM.decode_complete_wp}

{docstring FVM.empty_allowed_vacuous}

## `FVM.Core.Choice.Refine`
%%%
tag := "choice-layer-fvmchoicerefine"
%%%

Refinement, behaviour sets and triples along a refinement
({ref "choice-layer-refinement"}[Refinement]); relocation
({ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source]).

- {name}`FVM.SemM.Res`, {name}`FVM.SemM.isUB`, {name}`FVM.SemM.reachesUB_iff_isUB`,
  {name}`FVM.SemM.Match`, {name}`FVM.SemM.Admits` and {name}`FVM.SemM.RefinedBy`;
  {name}`FVM.SemM.isUB_of_match`, {name}`FVM.SemM.Match.comp`, {name}`FVM.SemM.Admits.comp`,
  {name}`FVM.SemM.refines_trans` and {name}`FVM.SemM.RefinedBy.trans`.
- Runs: {name}`FVM.SemM.run_bind_div`, {name}`FVM.SemM.run_bind_ok`,
  {name}`FVM.SemM.run_bind_error`; {name}`FVM.SemM.isUB_prepend`, {name}`FVM.SemM.Match.prepend`,
  {name}`FVM.SemM.Admits.prepend`, {name}`FVM.SemM.Match.isUB_iff`; {name}`FVM.SemM.run_le`,
  {name}`FVM.SemM.run_ret_of_le`, {name}`FVM.SemM.csup_run_ret`,
  {name}`FVM.SemM.csup_run_events`.
- The internal counter: {name}`FVM.SemM.atInt` and its lemmas; {name}`FVM.SemM.IntEqv`, with
  {name}`FVM.SemM.IntEqv.refl`, {name}`FVM.SemM.IntEqv.symm`, {name}`FVM.SemM.IntEqv.trans`,
  {name}`FVM.SemM.IntEqv.eq_atInt`, {name}`FVM.SemM.IntEqv.tick_env`,
  {name}`FVM.SemM.IntEqv.bump_env`, {name}`FVM.SemM.intEqv_bump_int_left` and
  {name}`FVM.SemM.intEqv_bump_int_right`; {name}`FVM.SemM.shiftRes`, a run moved from one start
  counter to another; {name}`FVM.SemM.run_decode`, {name}`FVM.SemM.run_choose`.
- Relocation: {name}`FVM.SemM.Reloc`, with {name}`FVM.SemM.Reloc.mono`, {name}`FVM.SemM.Reloc.ret`,
  {name}`FVM.SemM.Reloc.div`, {name}`FVM.SemM.Reloc.eq`, {name}`FVM.SemM.Reloc.local` and
  {name}`FVM.SemM.Reloc.same`; {name}`FVM.SemM.reloc_of_stateFn`, {name}`FVM.SemM.reloc_pure`,
  {name}`FVM.SemM.reloc_throw`, {name}`FVM.SemM.reloc_emit`, {name}`FVM.SemM.reloc_decode`,
  {name}`FVM.SemM.reloc_choose`, {name}`FVM.SemM.reloc_bind`, {name}`FVM.SemM.reloc_map`,
  {name}`FVM.SemM.reloc_get_bind`, {name}`FVM.SemM.reloc_modify`, {name}`FVM.SemM.reloc_liftExcept`,
  {name}`FVM.SemM.reloc_mapM`, {name}`FVM.SemM.reloc_forIn`, {name}`FVM.SemM.reloc_foldlM`,
  {name}`FVM.SemM.reloc_either`, {name}`FVM.SemM.reloc_chooseDef`, {name}`FVM.SemM.reloc_adm`,
  {name}`FVM.SemM.reloc_iter`; {name}`FVM.SemM.Reloc.match_shift` and
  {name}`FVM.SemM.refines_refl`.
- Behaviour sets: {name}`FVM.SemM.obs`, {name}`FVM.SemM.Beh`, {name}`FVM.SemM.obs_of_match`,
  {name}`FVM.SemM.match_of_obs`, {name}`FVM.SemM.beh_of_refines` and
  {name}`FVM.SemM.refines_of_beh`.
- {name}`FVM.SemM.triple_of_refines`.
- A program that is not relocatable: {name}`FVM.SemM.readTick`, {name}`FVM.SemM.not_reloc_readTick`
  and {name}`FVM.SemM.not_refl_readTick`.

Tests: `FVM.Tests.Core.Choice.Refine` shows that an internal choice resolved to a constant refines
it, while an environment answer fixed to a constant does not, nor do two environment answers in the
other order or one unused environment answer more or fewer; checks the behaviour-set view both
ways; fixes a choice inside a loop that emits; removes an unused internal choice, both ways, also
inside a loop that emits; takes an internal choice and an environment answer in the other order,
with equal runs at every oracle, so the two programs refine each other; proves that a frame
semantics with relocatable primitives refines itself, call by call; carries a triple along a
refinement; and shows the limit of
{ref "choice-layer-the-strength-of-a-refinement"}[The strength of a refinement].

{docstring FVM.SemM.Match}

{docstring FVM.SemM.RefinedBy}

{docstring FVM.SemM.refines_trans}

{docstring FVM.SemM.IntEqv}

{docstring FVM.SemM.Reloc}

{docstring FVM.SemM.refines_refl}

{docstring FVM.SemM.Beh}

{docstring FVM.SemM.beh_of_refines}

{docstring FVM.SemM.refines_of_beh}

{docstring FVM.SemM.triple_of_refines}

{docstring FVM.SemM.not_refl_readTick}

### Relocatable commands
%%%
tag := "choice-layer-relocatable-commands"
%%%

What is relocatable, and what can break relocation
({ref "choice-layer-the-side-condition-on-the-source"}[The side condition on the source]).

These are relocatable:

- returning a value, throwing, emitting, {name FVM.choose}`choose`, {name}`FVM.decode` and the
  commands of the decoders ({name}`FVM.SemM.reloc_pure`, {name}`FVM.SemM.reloc_throw`,
  {name}`FVM.SemM.reloc_emit`, {name}`FVM.SemM.reloc_choose`, {name}`FVM.SemM.reloc_decode`);
- {name FVM.either}`either` and {name FVM.chooseDef}`chooseDef` among relocatable computations
  ({name}`FVM.SemM.reloc_either`, {name}`FVM.SemM.reloc_chooseDef`);
- every bind, loop and call built from relocatable parts: relocation is closed under bind and
  admissible ({name}`FVM.SemM.reloc_bind`, {name}`FVM.SemM.reloc_iter`,
  {name}`FVM.SemM.reloc_callBig`).

These can break relocation:

- a {name MonadReader.read}`read` of the oracles, or a {name}`withReader` that reaches another
  index;
- a returned value that depends on the internal counter, as for {name FVM.SemM.readTick}`readTick`,
  which reads no answer;
- a command that ends with its internal counter before its start counter.

A language keeps the counters in its own state ({name}`FVM.HasTicks`), so its commands on that state
need care. One that reads no oracle and always halts is relocatable when its events and its value or
outcome do not depend on the internal counter, and its new state neither depends on that counter nor
changes it ({name}`FVM.SemM.reloc_of_stateFn`). A {name MonadState.get}`get` of the whole state is
not relocatable, since its value holds the internal counter, nor is a {name MonadStateOf.set}`set`
of a whole new state, which replaces it. Reading a part of the state other than the internal counter
is relocatable, and so is a {name}`modify` whose function neither reads nor changes that counter
({name}`FVM.SemM.reloc_modify`). A {name MonadState.get}`get` followed by a
{name MonadStateOf.set}`set` of the state it returned, mapped by such a function, is that
{name}`modify`: it is relocatable as a whole, through {name}`FVM.SemM.reloc_of_stateFn`, not through
bind, since the {name MonadState.get}`get` alone is not. A {name MonadState.get}`get` followed by
relocatable continuations that ignore the internal counter is relocatable too
({name}`FVM.SemM.reloc_get_bind`).

A relocatable run may set its internal counter back and read an index again, or skip one: it
depends on the answers between its start and final counters, not on where they lie. The definition
states that a run that never ends keeps its stream as an order on traces, for any run: the trace of
the run is below that of the relocated run. The proof of admissibility checks it event by event
({name}`FVM.SemM.reloc_adm`). Relocating back gives the converse, and the condition on a run that
halts rules out a relocated run that halts, so a run that never ends relocates to one with the same
stream ({name}`FVM.SemM.Reloc.div`).

## `FVM.Core.Choice.Congruence`
%%%
tag := "choice-layer-fvmchoicecongruence"
%%%

Refinement through bind, loops and calls ({ref "choice-layer-congruence"}[Congruence]).

- {name}`FVM.SemM.isUB.exists_error`, {name}`FVM.SemM.isUB_bind` and {name}`FVM.SemM.refines_pure`.
- Bind: {name}`FVM.SemM.splice`, {name}`FVM.SemM.bind_splice`, {name}`FVM.SemM.refines_bind` and
  {name}`FVM.SemM.refines_map`.
- Loops: {name}`FVM.SemM.SumRel`; the runs of a loop, {name}`FVM.SemM.run_kont_inl`,
  {name}`FVM.SemM.run_kont_inr`, {name}`FVM.SemM.run_iter_error`, {name}`FVM.SemM.run_iter_inl`,
  {name}`FVM.SemM.run_iter_inr`, {name}`FVM.SemM.run_iter_div`; {name}`FVM.SemM.Admits.sum_cases`,
  {name}`FVM.SemM.adm_ret_imp`, {name}`FVM.SemM.adm_events_le`; the lockstep run of two loops:
  {name}`FVM.SemM.LockStep.Pair`, the two loop states with the two states;
  {name}`FVM.SemM.LockStep.nxt`, one iteration of both; {name}`FVM.SemM.LockStep.seqC`, `k`
  iterations of both; {name}`FVM.SemM.LockStep.Seg`, the indices that the source consumes in
  iteration `k`; {name}`FVM.SemM.LockStep.loopOracle` and their lemmas;
  {name}`FVM.SemM.refines_iter`.
- Calls: {name}`FVM.SemM.ListRel`, stacks related frame by frame; {name}`FVM.SemM.FrameStepRel`,
  {name}`FVM.SemM.MStateRel`, {name}`FVM.SemM.FrameRefinedBy`; {name}`FVM.SemM.reloc_mstep`,
  {name}`FVM.SemM.refines_mstep`, {name}`FVM.SemM.refines_callBig` and
  {name}`FVM.SemM.reloc_callBig`.

Tests: `FVM.Tests.Core.Choice.Congruence` applies the three congruences to sources that take
internal choices where their targets use a constant: through bind, also with a target that is not
relocatable; through two loops that go round in lockstep, also forever; through the calls of a
recursive frame semantics; and all three in a loop whose body makes a call.

{docstring FVM.SemM.splice}

{docstring FVM.SemM.refines_bind}

{docstring FVM.SemM.SumRel}

{docstring FVM.SemM.LockStep.loopOracle}

{docstring FVM.SemM.refines_iter}

{docstring FVM.SemM.FrameRefinedBy}

{docstring FVM.SemM.refines_callBig}

{docstring FVM.SemM.reloc_callBig}

## `FVM.Core.Choice.Partial`
%%%
tag := "choice-layer-fvmchoicepartial"
%%%

Partial decoders, onto an allowed set computed during the run, which may be empty
({ref "choice-layer-partial-decoders"}[Partial decoders]). The module imports nothing.

- {name}`FVM.PartialDecoder` `dec Allowed`, with its fields {name FVM.PartialDecoder.spec}`spec`,
  {name FVM.PartialDecoder.complete}`complete` and {name FVM.PartialDecoder.none_empty}`none_empty`.
- {name}`FVM.PartialDecoder.isSome_iff`, {name}`FVM.PartialDecoder.forall_of_allowed`,
  {name}`FVM.PartialDecoder.allowed_of_forall`.

Tests: `FVM.Tests.Core.Choice.Partial`: a partial decoder onto the free slots of a table, which
fails when every slot is taken, proved to be one, with {name}`FVM.PartialDecoder.isSome_iff`,
{name}`FVM.PartialDecoder.forall_of_allowed` and its fields applied.

{docstring FVM.PartialDecoder}

{docstring FVM.PartialDecoder.isSome_iff}

## `FVM.Core.Choice.RelocWalk`
%%%
tag := "choice-layer-fvmchoicerelocwalk"
%%%

Relocation in the walker's kit ({ref "choice-layer-the-side-condition-on-the-source"}[The side
condition on the source]). The registrations sit in a module of their own, so that a module that
imports refinement does not load the walker. The walk leaves the conditions on the internal counter
as side goals, which `rfl` closes when the functions read or set other fields.
{name FVM.either}`either`, {name FVM.chooseDef}`chooseDef`, loops of {name FVM.iter}`iter`, loops
over an array and calls are not registered, and handlers have no rule.

- {name}`FVM.SemM.reloc_closed`: {name}`FVM.SemM.Reloc` is a closed property.
- Registered `@[semwalk]`: {name}`FVM.SemM.reloc_pure`, {name}`FVM.SemM.reloc_throw`,
  {name}`FVM.SemM.reloc_emit`, {name}`FVM.SemM.reloc_decode`, {name}`FVM.SemM.reloc_choose`,
  {name}`FVM.SemM.reloc_bind`, {name}`FVM.SemM.reloc_map`, {name}`FVM.SemM.reloc_get_bind`,
  {name}`FVM.SemM.reloc_modify`, {name}`FVM.SemM.reloc_liftExcept`, {name}`FVM.SemM.reloc_mapM`,
  {name}`FVM.SemM.reloc_forIn` and {name}`FVM.SemM.reloc_foldlM`.

Tests: `FVM.Tests.Core.Choice.RelocWalk`: relocation of a definition by one walk, from a registered
leaf of its own: internal choices, an event, a loop of environment answers, a lifted result, a
{name MonadState.get}`get` whose continuation reads only the environment counter, and a
{name}`modify` of that counter, their side goals closed by `rfl`.

{docstring FVM.SemM.reloc_closed}

{docstring FVM.SemM.reloc_get_bind}

{docstring FVM.SemM.reloc_modify}

## Using the choice layer
%%%
tag := "choice-layer-using-the-choice-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a choice and its allowed set, with a decoder that lands in it
  * a command and its triple, which `vcgen` applies for the commands of FVM's decoders
  * {name}`FVM.decode` and {name}`FVM.decode_spec`, applied by a proof, or specialized to the
    language's command and registered; or a command with its registered triple, such as
    {name}`FVM.chooseLe_spec`
*
  * a decoder onto the allowed set
  * a precondition over the allowed values that asks no more than correctness at every oracle,
    for a postcondition that does not read the oracles
  * {name}`FVM.decode_complete_wp`, through {name}`FVM.decode_complete`
*
  * two computations, or several interchangeable definitions
  * a choice among them, correct when each is
  * {name}`FVM.either` and {name}`FVM.either_spec`; {name}`FVM.chooseDef` and
    {name}`FVM.chooseDef_spec`, applied by a proof
*
  * a class `U` of outcomes, and relations on values and on states
  * refinement, transitive
  * {name}`FVM.SemM.RefinedBy`, {name}`FVM.SemM.refines_trans`
*
  * a command of the language on its state that reads no oracle, always halts, and neither depends
    on nor changes the internal counter; FVM's own commands
  * relocation of the command, and of every sequence, loop and call built from relocatable parts
  * {name}`FVM.SemM.reloc_of_stateFn`; {name}`FVM.SemM.reloc_pure`, {name}`FVM.SemM.reloc_throw`,
    {name}`FVM.SemM.reloc_emit`, {name}`FVM.SemM.reloc_decode`, {name}`FVM.SemM.reloc_either`,
    {name}`FVM.SemM.reloc_chooseDef`; {name}`FVM.SemM.reloc_bind`, {name}`FVM.SemM.reloc_iter`,
    {name}`FVM.SemM.reloc_callBig`
*
  * a definition built from relocatable parts, and registered relocation lemmas for those it uses
  * its relocation, by one walk of its body
  * `semwalk`, with the rules of `FVM.Core.Choice.RelocWalk`
*
  * a choice whose allowed set is computed, and may be empty
  * a decoder that fails exactly on the empty set, sound and onto otherwise
  * {name}`FVM.PartialDecoder`, {name}`FVM.PartialDecoder.isSome_iff`
*
  * a relocatable program, and a reflexive relation on values
  * it refines itself, on states equal up to the internal counter
  * {name}`FVM.SemM.refines_refl`
*
  * a relocatable program, a reflexive relation on values, two start states equal up to the
    internal counter, and internal oracles that agree from the two counters on
  * matching runs, by which a source re-aligns its internal oracle, as when a transformation
    removes an unused internal choice
  * {name}`FVM.SemM.Reloc.match_shift`
*
  * relocatable sources, and targets whose parts refine theirs
  * refinement of their sequences, and of their loops and calls in lockstep
  * {name}`FVM.SemM.refines_bind`, {name}`FVM.SemM.refines_iter`;
    {name}`FVM.SemM.FrameRefinedBy`, then {name}`FVM.SemM.refines_callBig`
*
  * a triple of a source whose outcome postcondition excludes `U`, with pre- and postconditions
    that carry along the relations
  * a triple of every target that refines it
  * {name}`FVM.SemM.triple_of_refines`
*
  * a refinement with equality on values and {name FVM.SemM.IntEqv}`IntEqv` on states
  * inclusion of behaviour sets, and the converse for a relocatable source
  * {name}`FVM.SemM.beh_of_refines`, {name}`FVM.SemM.refines_of_beh`
:::
