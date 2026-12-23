import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The iteration layer" =>
%%%
tag := "iteration-layer"
%%%

The semantics gives a program one shape: a control-flow graph, for instance, is one flat loop over
its blocks. A proof often wants another shape, such as one loop per loop of a nest, or one step per
path between the places where it puts its assertions. The iteration layer proves the equations
that let a proof rewrite a loop into the shape it wants. Each says that two loops of different
shapes have the same meaning, with plain `=`, in every lawful monad that has the type classes of
the {ref "base-layer"}[base layer], so what the proof shows of one shape holds of the other.

The layer also runs loops. Lean's kernel cannot evaluate the loop operator {name}`FVM.iter`, so the
layer runs a loop for at most a given number of steps, and says when the result is the loop's.

- {ref "iteration-layer-when-two-loops-are-equal"}[When two loops are equal]: how an equation
  between loops is proved, and two laws that relate loops on different states.
- {ref "iteration-layer-path-compression"}[Path compression],
  {ref "iteration-layer-nested-and-flat-loops"}[Nested and flat loops],
  {ref "iteration-layer-sequencing-and-moving-code"}[Sequencing and moving code] and
  {ref "iteration-layer-solving-one-loop-at-a-time"}[Solving one loop at a time]: the laws that
  reshape a loop or a system of loops.
- {ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel] and
  {ref "iteration-layer-enough-fuel-gives-the-loop"}[Enough fuel gives the loop]: runs with a bound
  on their steps, and when they give the loop's result.

Most laws about loops need {name}`LawfulMonad` besides the order type classes, since their proofs
rewrite with the monad laws. Those that compose a loop with the code after it also need
{name}`FVM.BindAdm`, which makes the property that their proofs carry admissible
({ref "base-layer-what-fvm-asks-of-a-monad"}[What FVM asks of a monad]). Bounded runs need
{name}`FVM.Stuck`, a least computation that a program can compute with. The layer also lets
`partial_fixpoint` accept a recursive call inside {name}`tryCatch`, which runs an error handler
when an exception is thrown
({ref "iteration-layer-fvmiterationcombinators"}[FVM.Core.Iteration.Combinators]). The
{ref "iteration-layer-reference"}[reference] lists the declarations.

```lean -show
namespace Iteration
```

```lean
open Lean.Order FVM

variable {m : Type → Type} [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]
  {S R : Type}
```

# When two loops are equal
%%%
tag := "iteration-layer-when-two-loops-are-equal"
%%%

An equation between loops is proved as `⊑` both ways, since fixpoint induction cannot prove an
equation
({ref "background-why-fixpoint-induction-needs-admissibility"}[Why fixpoint induction needs
admissibility]). Two laws package the common cases.

_Uniformity_ relates two loops through a map `φ` of states. If `φ` carries each step of the first
loop onto a step of the second, it carries the runs too:

```lean
example {S₁ S₂ : Type} (φ : S₁ → S₂) (step₁ : S₁ → m (S₁ ⊕ R)) (step₂ : S₂ → m (S₂ ⊕ R))
    (hφ : ∀ s, step₂ (φ s) = Sum.map φ id <$> step₁ s) (s : S₁) :
    iter step₂ (φ s) = iter step₁ s :=
  congrFun (iter_uniform φ step₁ step₂ hφ) s
```

With it a proof forgets a part of the state that the result does not read, renames the blocks of a
control-flow graph, or embeds a graph in a larger one.

_Lockstep simulation_ relates two loops through a relation `Rl` of states. For every pair of
related states, it asks for one computation `c` that runs the two steps together. `c` ends either
with a pair of related successors, or with the result that both steps leave with. Each of the two
steps is `c` with the other side forgotten. Then related states have equal runs:

```lean
example {S₁ S₂ : Type} (Rl : S₁ → S₂ → Prop)
    (step₁ : S₁ → m (S₁ ⊕ R)) (step₂ : S₂ → m (S₂ ⊕ R))
    (both : ∀ s₁ s₂, Rl s₁ s₂ → ∃ c : m ({p : S₁ × S₂ // Rl p.1 p.2} ⊕ R),
      step₁ s₁ = Sum.map (·.1.1) id <$> c ∧ step₂ s₂ = Sum.map (·.1.2) id <$> c)
    (s₁ : S₁) (s₂ : S₂) (h : Rl s₁ s₂) : iter step₁ s₁ = iter step₂ s₂ :=
  iter_sim Rl step₁ step₂ both s₁ s₂ h
```

One computation for both steps means that they make the same effects, in the same order. The trace
layer uses the law to show that two event steps that take the same step on a set of states, which
their continuing steps do not leave, have the same run from each of its states
({name}`FVM.TStep.AgreeOn.run_eq`, {ref "trace-layer-budgets-on-the-trace-base"}[Budgets on the
trace base]), and the library `Concurrency.Pool` to show that a pool of one thread runs as that
thread. Its limit is the lockstep: one step on each side.

# Path compression
%%%
tag := "iteration-layer-path-compression"
%%%

A proof by invariants places assertions at some states only, its _cut points_, and proves each
path from one cut point to the next. _Path compression_ makes each such path one step. Given a
test `N` of the states that are not cut points, the compressed step `comp N step`
({name}`FVM.comp`) runs `step`, and goes on while the successor passes `N`. Compression never
changes the loop, for every `N`. Like every law that composes a loop with more code, it needs
{name}`FVM.BindAdm`:

```lean
variable [BindAdm m]

example (N : S → Bool) (step : S → m (S ⊕ R)) (s : S) :
    comp N step s = (step s >>= fun
      | .inl s' => if N s' then comp N step s' else pure (.inl s')
      | .inr r => pure (.inr r)) := by
  rw [comp]; rfl

example (N : S → Bool) (step : S → m (S ⊕ R)) : iter (comp N step) = iter step :=
  iter_comp N step
```

So the cut points are the proof's choice: a wrong choice can make a proof fail, never make it
unsound. The machine layer takes the block entries as cut points, to turn a function's loop over
frames into a loop over blocks
({ref "machine-layer-path-compression-and-the-proof-pipeline"}[Path compression and the proof
pipeline]).

# Nested and flat loops
%%%
tag := "iteration-layer-nested-and-flat-loops"
%%%

A loop nest means the same as the flat loop over the same states. A _classifier_ `c : S → Bool`
picks the states that stay in the inner loop; at every other state, the inner loop exits to the
outer one. `tagBy c` ({name}`FVM.tagBy`) marks each successor so, and the nested loop equals the
flat loop for every classifier:

```lean
example (c : S → Bool) (step : S → m (S ⊕ R)) :
    iter (iter fun s => tagBy c <$> step s) = iter step :=
  iter_nest c step
```

The proof rests on the _codiagonal law_: a loop around a loop is the flat loop that treats both
"go round again" exits alike.

This settles a design decision: the semantics of a control-flow graph is the flat loop, and
nesting is a rewrite. An analysis that finds the loop nest matters for useful invariants, never for
soundness.

# Sequencing and moving code
%%%
tag := "iteration-layer-sequencing-and-moving-code"
%%%

A proof can also take a control-flow graph one region at a time. Split its states in two parts,
`S₁ ⊕ S₂`, where the second part never jumps back into the first. The first part's step `step₁`
goes round in the first part, jumps into the second, or leaves; the second part's step `step₂`
stays in the second. {name}`FVM.seqStep` runs the whole graph, and {name}`FVM.part1` runs the first
part alone, leaving with the second part's state at a jump. _Sequencing_ says that the whole run is
the first part, then the second:

```lean
example {S₁ S₂ : Type} (step₁ : S₁ → m ((S₁ ⊕ S₂) ⊕ R)) (step₂ : S₂ → m (S₂ ⊕ R)) (a : S₁) :
    iter (seqStep step₁ step₂) (.inl a) = (iter (part1 step₁) a >>= kont (iter step₂)) :=
  iter_seq step₁ step₂ a
```

Two more laws move code across a loop. _Naturality_ moves code that runs after a loop onto the
loop's exit, inside it: a loop followed by more code is one loop. The _rolling rule_ splits a step
in two, `f` then `g`. The loop of that step is `f` once, followed by the loop whose step is `g`
then `f`:

```lean
example {A B C : Type} (f : A → m (A ⊕ B)) (k : B → m C) (a : A) :
    (iter f a >>= k) = iter (fun a => f a >>= fun
      | .inl a' => pure (.inl a')
      | .inr b => Sum.inr <$> k b) a :=
  congrFun (iter_natural f k) a

example {A B C : Type} (f : A → m (B ⊕ C)) (g : B → m (A ⊕ C)) (a : A) :
    iter (fun a => f a >>= fun | .inl b => g b | .inr c => pure (.inr c)) a
      = (f a >>= kont (iter fun b => g b >>= fun | .inl a => f a | .inr c => pure (.inr c))) :=
  iter_dinatural f g a
```

With `f` the loop's test and `g` the code it repeats, the rolling rule is the equation of _loop
rotation_, which turns `while c do b` into a test of `c` followed by `do b while c`. The library
`Concurrency.Pool` uses naturality to show that a pool of one thread runs as its thread's loop. No
layer or library uses the rolling rule; it justifies a compiler's reshaping of loops. With the
unfolding equation ({ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]),
uniformity and the codiagonal law, these two are the five laws that the literature asks of a loop
operator ({ref "credits-the-base-and-iteration-layers"}[Credits]), against which a reader can check
{name}`FVM.iter`.

# Solving one loop at a time
%%%
tag := "iteration-layer-solving-one-loop-at-a-time"
%%%

A system of recursive equations can be solved one unknown at a time. A control-flow graph is such
a system: the meaning of each block is one unknown, and its equation runs the block, then the
unknowns of the blocks it jumps to. Lean defines a group of mutually recursive `partial_fixpoint`
definitions as one least fixpoint over tuples, with {name}`Lean.Order.fix`.

Take two equations, `x = f (x, y)` and `y = g (x, y)`. Solve the second for `y` as a function of
`x`, substitute it in the first, and solve that for `x`: {name}`FVM.bekic` says that the result is
the least solution. When the equation of `y` does not mention `y`, as for a block `y` that never
jumps to itself, the second equation already gives `y` as a function of `x`, and `y` is
substituted away. What remains
is the equation of `x`, the _loop header_, the block that every cycle of jumps passes through.

The example states this substitution case, {name}`FVM.bekic_subst`. Here `×'` is {name}`PProd`,
the pair type of a mutual group, and {name}`FVM.Bekic.joint` packs the two equations into one
function on pairs:

```lean
universe u v
variable {α : Sort u} {β : Sort v} [CCPO α] [CCPO β]

example (f : α ×' β → α) (g : α → β) (hf : monotone f) (hg : monotone g) :
    (fix (Bekic.joint f fun p => g p.1) (Bekic.joint_mono f _ hf fun _ _ h => hg _ _ h.1)).1
      = fix (fun x => f ⟨x, g x⟩) (fun _ _ h => hf _ _ ⟨h, hg _ _ h⟩) := by
  rw [bekic_subst f g hf hg]
```

No layer uses these lemmas, since FVM writes mutually recursive functions as one function over
calls. They serve proofs about a `mutual` block of `partial_fixpoint` definitions. With the nesting
law, they make the order in which a proof solves a system a matter of convenience.

# Running a loop with fuel
%%%
tag := "iteration-layer-running-a-loop-with-fuel"
%%%

A proof by `rfl` or `decide` checks a goal by evaluating it, in Lean's _kernel_, the checker that
every proof passes through. The kernel cannot evaluate {name}`FVM.iter`. A least fixpoint is a
supremum ({ref "background-chains-and-the-bottom"}[Chains and the bottom]), and the type class
{name}`CCPO` only states that suprema exist, so Lean picks them by classical choice, which does not
compute. Compiled code, which `#guard` and `#eval` run, does run {name}`FVM.iter`, but does not
return on a loop that never ends ({ref "maintaining-pitfalls"}[Pitfalls]).

In the kernel, and on a loop that may not end, FVM runs a loop by an _unrolling_ instead:
`iterFuel step k` ({name}`FVM.iterFuel`) takes at most `k` steps, the step that leaves included,
and continues with the bottom where the loop has not left by then. `k` is its _fuel_. Both
equations hold by `rfl`:

```lean
variable [Stuck m]

example (step : S → m (S ⊕ R)) (s : S) : iterFuel step 0 s = stuck := rfl

example (step : S → m (S ⊕ R)) (k : Nat) (s : S) :
    iterFuel step (k + 1) s = (step s >>= kont (iterFuel step k)) := rfl
```

Here {name FVM.Stuck.stuck}`stuck` is the _computable bottom_ of the type class {name}`FVM.Stuck`,
an element below every computation that a program can compute with. {name Lean.Order.bot}`⊥` cannot
serve: it is a supremum too, that of the empty chain, so it does not compute, even over
{name}`Option`, where it equals {name Option.none}`none`. There {name FVM.Stuck.stuck}`stuck` is
{name Option.none}`none` itself, and {name}`ExceptT`, {name}`StateT` and {name}`ReaderT` lift it.

Where the fuel runs out, the unrolling continues with the bottom, the least divergence, and
not with an error. So every unrolling is below the loop, and more fuel gives a more defined result:

```lean
example (step : S → m (S ⊕ R)) (k : Nat) (s : S) : iterFuel step k s ⊑ iter step s :=
  iterFuel_le_iter step k s

example (step : S → m (S ⊕ R)) {k k' : Nat} (h : k ≤ k') (s : S) :
    iterFuel step k s ⊑ iterFuel step k' s :=
  iterFuel_mono step h s
```

A distinct "timeout" outcome would be a value that the loop never returns, so results found with
fuel would not transfer to the loop. The cost: over {name}`Option`, out of fuel is
{name Option.none}`none`, which loses the state of the run so far. Over the trace base, out of fuel
is the `div` of the events emitted so far, and {name FVM.Stuck.stuck}`stuck` itself is the `div`
of no event ({ref "bases-the-classes-of-t"}[The type classes of `T`]).

A proof that follows a run step by step needs its first steps without a bottom.
{name}`FVM.iterN` `step n s` is the state after at most `n` steps: `.inl s'` if the loop still runs
at `s'`, `.inr r` if it has returned `r`. It recurses on `n`, with no fixpoint, so it computes
wherever the step does. The loop is those steps, then the loop again from where they stopped
({name}`FVM.iter_eq_iterN`), and with "still running" read as {name FVM.Stuck.stuck}`stuck`, they
are the unrolling with fuel `n` ({name}`FVM.iterN_stuck_eq_iterFuel`). The machine layer reads a
run of its machine this way ({ref "machine-layer-small-steps"}[Small steps]).

# Enough fuel gives the loop
%%%
tag := "iteration-layer-enough-fuel-gives-the-loop"
%%%

A value is _maximal_ when it is below nothing but itself. Every unrolling is below the loop, so an
unrolling with a maximal value is the loop:

```lean
example (step : S → m (S ⊕ R)) (k : Nat) (s : S)
    (h : ∀ y, iterFuel step k s ⊑ y → y = iterFuel step k s) :
    iter step s = iterFuel step k s :=
  iter_eq_iterFuel_of_maximal step k s h
```

Over {name}`Option`, `some r` is maximal, so a result found with fuel is the loop's result.
Conversely, the loop returns `r` only if some fuel suffices: fuel loses no result. This is _fuel
adequacy_:

```lean
example (step : S → Option (S ⊕ R)) (s : S) (r : R) :
    iter step s = some r ↔ ∃ k, iterFuel step k s = some r :=
  iter_eq_some_iff step s r
```

Finite unrollings suffice, although the construction of the least fixpoint may go past them
({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]). Fixpoint induction
proves it, with the property "every result of a candidate `X` is a result of some unrolling". The
property holds of `⊥`, which has no result. One round of the body keeps it: a step, then an
unrolling with fuel `k`, is the unrolling with fuel `k + 1`. And suprema keep it, because the order
of {name}`Option` is flat: a supremum gives a result only if an element of its chain gives it. So
no result appears only past the finite approximations.

The machine layer extends both facts to every base that says how a run ends, where a law of the
base's result view takes the place of flatness
({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]). It builds
bounded checks on them: a failure found within `k` steps is a failure of the loop, and a proof that
the unrolling never runs out of fuel is a proof about the loop
({ref "machine-layer-fvmmachinebounded"}[FVM.Core.Machine.Bounded]).

# How the parts fit
%%%
tag := "iteration-layer-how-the-parts-fit"
%%%

Every law of the layer is an equation between loops, or loops followed by code, except solving
one unknown at a time, an equation between least fixpoints on pairs. Each is proved as two
inequalities, each by the prefixed-point rule or by fixpoint induction
({ref "background-proof-principles"}[Proof principles]), or follows from one that is. The laws that
need {name}`FVM.BindAdm` are marked. The last two rows are of another kind: they relate a loop to
its runs with a bound on their steps. The equation of the first `n` steps is proved by unfolding
the loop `n` times, and the fuel lemmas are not equations: they compare a loop with its unrollings,
which are below it.

:::table +header
*
  * law or lemma
  * what it says
  * declaration
  * {name}`FVM.BindAdm`
*
  * uniformity
  * a map of states that carries each step of one loop onto a step of the other carries the runs
  * {name}`FVM.iter_uniform`, {name}`FVM.iter_embed`
  * no
*
  * lockstep simulation
  * related states whose steps run together have equal runs
  * {name}`FVM.iter_sim`
  * no
*
  * path compression
  * the loop of the compressed step is the loop
  * {name}`FVM.iter_comp`
  * yes
*
  * nesting, the codiagonal law
  * a loop nest, for any classifier, is the flat loop
  * {name}`FVM.iter_nest`, {name}`FVM.iter_codiagonal`
  * yes
*
  * sequencing
  * a graph whose second part never jumps back runs as its first part, then its second
  * {name}`FVM.iter_seq`
  * yes
*
  * naturality
  * code after a loop moves onto the loop's exit
  * {name}`FVM.iter_natural`
  * yes
*
  * the rolling rule
  * the loop of `f` then `g` is `f`, then the loop of `g` then `f`
  * {name}`FVM.iter_dinatural`
  * no
*
  * solving one unknown at a time
  * the least solution of two equations, found one unknown after the other
  * {name}`FVM.bekic`, {name}`FVM.bekic_subst`
  * no
*
  * the first `n` steps
  * the loop is its first `n` steps, then the loop from where they stopped; with "still running"
    read as the bottom, they are below the loop, and read as {name FVM.Stuck.stuck}`stuck`, they
    are the unrolling with fuel `n`
  * {name}`FVM.iter_eq_iterN`, {name}`FVM.iterN_le_iter`, {name}`FVM.iterN_stuck_eq_iterFuel`
  * no; {name}`FVM.Stuck` for the unrolling
*
  * fuel
  * every unrolling is below the loop; one with a maximal value is the loop; over {name}`Option`,
    some unrolling finds every result
  * {name}`FVM.iterFuel_le_iter`, {name}`FVM.iter_eq_iterFuel_of_maximal`,
    {name}`FVM.iter_eq_some_iff`
  * no; {name}`FVM.Stuck`
:::

# What the layer leaves open
%%%
tag := "iteration-layer-what-the-layer-leaves-open"
%%%

- Lockstep simulation relates two loops one step against one step
  ({ref "iteration-layer-when-two-loops-are-equal"}[When two loops are equal]). A simulation in
  which one loop takes several steps for one step of the other has no law of its own. Path
  compression makes the several steps one when a test on that loop's states marks where the two
  loops meet; a meeting point that depends on the other loop's state is left open.
- A recursive call inside {name}`tryCatch` is accepted only with a fixed error handler, which may
  not make the recursive call itself, and only in `ExceptT ε m` or a reader around it
  ({ref "iteration-layer-fvmiterationcombinators"}[FVM.Core.Iteration.Combinators]).

# Reference
%%%
tag := "iteration-layer-reference"
%%%

## `FVM.Core.Iteration.Laws`
%%%
tag := "iteration-layer-fvmiterationlaws"
%%%

Program equations, for `[Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]`. The laws that
compose a loop with more code also need {name}`FVM.BindAdm`: {name}`FVM.iter_comp`,
{name}`FVM.iter_codiagonal`, {name}`FVM.iter_nest`, {name}`FVM.iter_natural` and
{name}`FVM.iter_seq`.

- {name}`FVM.iter_embed` states uniformity with the embedding applied after the step: a loop on a
  large state space, started in the image of an embedding `g`, is the loop on the small one, when
  the large step on `g x` is the small step on `x` followed by `g`. It embeds a small loop in a
  larger one, such as a control-flow graph in a larger graph; no layer calls it.
- {name}`FVM.flat2` merges the two "continue" exits of a loop around a loop, in
  {name}`FVM.iter_codiagonal`; {name}`FVM.tagBy` builds the nested loop of {name}`FVM.iter_nest`
  from a classifier.
- {name}`FVM.TStep.AgreeOn.run_eq` uses lockstep simulation, {name}`FVM.iter_sim`.
- {name}`FVM.seqStep` and {name}`FVM.part1` are the two sides of {name}`FVM.iter_seq`: the whole
  control-flow graph, and its first part alone.
- {name}`FVM.kont_bind_mono` is used by {name}`FVM.iter_uniform` and by the fuel lemmas
  {name}`FVM.iterFuel_le_iter` and {name}`FVM.iterFuel_le_succ`.

Worked example: `FVM.Tests.Core.Iteration.Laws` instantiates the laws at {name}`Option` and at
`ExceptT String (StateT (List Nat) Option)` (lockstep simulation, uniformity and
{name}`FVM.iter_embed` at the latter only), and runs a nested, a path-compressed and a sequenced
loop to the flat loop's result.

{docstring FVM.iter_eq_of_cross}

{docstring FVM.iter_uniform}

{docstring FVM.comp}

{docstring FVM.iter_comp}

{docstring FVM.iter_codiagonal}

{docstring FVM.iter_nest}

{docstring FVM.iter_dinatural}

{docstring FVM.iter_natural}

{docstring FVM.iter_sim}

{docstring FVM.iter_sim_le}

{docstring FVM.iter_seq}

{docstring FVM.kont_bind_mono}

## `FVM.Core.Iteration.Bekic`
%%%
tag := "iteration-layer-fvmiterationbekic"
%%%

Systems of two equations solved one unknown at a time, for {name}`Lean.Order.fix` on a product of
two chain-complete orders, `α ×' β`. With monotone equations `x = f (x, y)` and `y = g (x, y)`, the
least solution is found component by component: first `ŷ x`, the least solution of `y = g (x, y)`
for a fixed `x`, then `x*`, the least solution of `x = f (x, ŷ x)`. Only {name}`Lean.Order.fix_eq`,
{name}`Lean.Order.fix_induct` and monotonicity are used, no continuity.

- {name}`FVM.Bekic.yhat` is `ŷ` and {name}`FVM.Bekic.xstar` is `x*`, with the monotonicity lemmas
  {name}`FVM.Bekic.joint_mono`, {name}`FVM.Bekic.inner_mono`, {name}`FVM.Bekic.yhat_mono` and
  {name}`FVM.Bekic.outer_mono`.
- {name}`FVM.bekic_fst` is the first component of {name}`FVM.bekic`.
- {name}`FVM.fix_transport` moves between a sum of states, the form of {name}`FVM.iter`, and a
  product of unknowns, the form of these lemmas.

No layer calls these lemmas; the explanation says why they are kept
({ref "iteration-layer-solving-one-loop-at-a-time"}[Solving one loop at a time]).

Worked example: `FVM.Tests.Core.Iteration.Bekic` eliminates a block that is not a loop header from a
system of two blocks, and instantiates {name}`FVM.bekic_fst`, {name}`FVM.fix_transport` and
{name}`FVM.fix_le_of_prefixed`.

{docstring FVM.Bekic.joint}

{docstring FVM.bekic}

{docstring FVM.bekic_subst}

{docstring FVM.fix_le_of_prefixed}

{docstring FVM.fix_mono}

{docstring FVM.admissible_le}

{docstring FVM.fix_transport}

## `FVM.Core.Iteration.Fuel`
%%%
tag := "iteration-layer-fvmiterationfuel"
%%%

Bounded unrolling of {name}`FVM.iter`, and its first `n` steps.

- {name FVM.Stuck.stuck}`stuck` and {name FVM.Stuck.stuck_le}`stuck_le` are exported into `FVM`;
  {name}`FVM.stuck_eq_bot` says that {name FVM.Stuck.stuck}`stuck` is {name}`Lean.Order.bot`.
- Instances: `Stuck Option` ({name FVM.Stuck.stuck}`stuck` is {name Option.none}`none`), and the
  lifts through {name}`ExceptT`, {name}`StateT` and {name}`ReaderT`. A base defined in a higher
  layer states its own instance, as the trace base does
  ({ref "bases-fvmtracefuel"}[`FVM.Core.Trace.Fuel`]).
- {name}`FVM.iterFuel_zero` and {name}`FVM.iterFuel_succ` are the two equations of
  {name}`FVM.iterFuel`, both by `rfl`. {name}`FVM.iterFuel_le_succ` and {name}`FVM.iterFuel_mono`:
  more fuel is more defined.
- The form of {name}`FVM.iter_eq_iterFuel_of_maximal` on a base with a result view,
  {name}`FVM.SemB.iter_eq_iterFuel_of_ret`, is in
  {ref "machine-layer-fvmmachinebounded"}[FVM.Core.Machine.Bounded].
- Over {name}`Option`: {name}`Option.eq_of_some_le` (`some a` is maximal in the flat order),
  {name}`FVM.iter_eq_some_of_iterFuel` (a result found with fuel is the loop's result) and
  {name}`FVM.iter_eq_some_iff` (fuel adequacy:
  `iter step s = some r ↔ ∃ k, iterFuel step k s = some r`). The generalisation to every base with a
  result view is {name}`FVM.ResultView.view_iter_iff`
  ({ref "machine-layer-fvmmachineview"}[machine]).
- {name}`FVM.iterN` `step n s`, with the equations {name}`FVM.iterN_zero`, {name}`FVM.iterN_succ`,
  {name}`FVM.iterN_one`, {name}`FVM.iterN_succ'` and {name}`FVM.iterN_add`.
- {name}`FVM.iter_eq_iterN`: `iter step s = iterN step n s >>= kont (iter step)`, for every `n`.
- A prefix against the loop: {name}`FVM.iterN_le_iter`; {name}`FVM.iter_of_iterN_inr` (a prefix that
  returned with effects `y` in every branch is the loop); {name}`FVM.iter_of_iterN_inl` (a prefix
  with no effect does not change the loop); {name}`FVM.iterN_stuck_eq_iterFuel` (a prefix is an
  unrolling).

Worked example: `FVM.Tests.Core.Iteration.Fuel`. It runs {name}`FVM.iterFuel` at {name}`Option` and
at a monad built from transformers with an event log, shows that out of fuel is
{name Option.none}`none` (which loses the events so far), proves the result of an unrolling by
`decide`, and transfers it to {name}`FVM.iter` by {name}`FVM.iter_eq_some_of_iterFuel`.

{docstring FVM.Stuck}

{docstring FVM.iterFuel}

{docstring FVM.iterFuel_le_iter}

{docstring FVM.iter_eq_iterFuel_of_maximal}

{docstring FVM.iterN}

{docstring FVM.iter_eq_iterN}

{docstring FVM.iterN_le_iter}

{docstring FVM.iterN_stuck_eq_iterFuel}


## `FVM.Core.Iteration.Combinators`
%%%
tag := "iteration-layer-fvmiterationcombinators"
%%%

Monotonicity lemmas that let `partial_fixpoint` accept a recursive call under {name}`tryCatch` with
a fixed error handler. Its automation does not see through {name}`tryCatch`, and a test checks that
`partial_fixpoint` rejects such a call without these lemmas. Catching binds the protected
computation's run, so with the error handler fixed it is monotone for any {name}`MonoBind` base;
no flat order is needed. The limit is the fixed error handler: it may not make the recursive call
itself.

- {name}`FVM.monotone_tryCatch_ExceptT` and {name}`FVM.monotone_tryCatch_ReaderT` are stated over
  the order derived from {name}`CCPO`, the one `partial_fixpoint` asks about.

For {name}`withReader` around a recursive call, see {name}`FVM.monotone_withReader`
({ref "base-layer-fvmitermorph"}[base layer]).

Worked example: `FVM.Tests.Core.Iteration.Combinators` defines three functions by `partial_fixpoint`
with a recursive call under {name}`tryCatch` (or `try … catch`) and runs them.

{docstring ExceptT.tryCatch_mono}

{docstring FVM.monotone_tryCatch_ExceptT}

{docstring FVM.monotone_tryCatch_ReaderT}

## Using the iteration layer
%%%
tag := "iteration-layer-using-the-iteration-layer"
%%%

- *Restructure a loop* without changing its meaning: compress paths ({name}`FVM.iter_comp`), nest or
  flatten ({name}`FVM.iter_nest`, {name}`FVM.iter_codiagonal`), split a control-flow graph in
  sequence ({name}`FVM.iter_seq`), or move a continuation inside ({name}`FVM.iter_natural`).
- *Relate two loops*: by a map of states ({name}`FVM.iter_uniform`, {name}`FVM.iter_embed`) or by a
  coupled relation ({name}`FVM.iter_sim`).
- *Run a loop in the kernel* (`rfl`, `decide`), or in a test on a loop that may not end:
  `iterFuel step k s` with enough fuel. `#guard` can also run {name}`FVM.iter` itself on a loop
  that ends. {name}`FVM.iter_eq_some_of_iterFuel` then gives the loop's result over
  {name}`Option`. On the monad {name}`FVM.SemB` the same transfer, and the bounded checks built on
  it, are in `FVM.Core.Machine.Bounded` ({ref "machine-layer-fvmmachinebounded"}[machine]).

```lean -show
end Iteration
```
