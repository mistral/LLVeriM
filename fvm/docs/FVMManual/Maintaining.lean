import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.Concurrency.Pool
import FVM.Libraries.Concurrency.PoolLogic
import FVM.Libraries.FrontendKit
import FVM.Libraries.IEEEFloat
import FVM.Libraries.Memory.Binding
import FVM.Libraries.Memory.Races
import FVM.Libraries.OS

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Working on FVM" =>
%%%
tag := "maintaining"
%%%

This chapter is for people who review or make a change to FVM. FVM's rules, and its checklists,
are in `CONTRIBUTING.md`, at the root of FVM's package; how to build this manual is in
`docs/README.md`. This chapter gives the reasons behind them: why each check exists and what it
catches, what the tests are for and how they differ from validation, how the code is named, how
docstrings cite this manual, and the pitfalls met so far.

# Where the code lives
%%%
tag := "maintaining-where-the-code-lives"
%%%

`CONTRIBUTING.md` lists the folders. FVM's code is under `FVM/`, and a module's name is its path
from the root of FVM's package: the core is in `FVM/Core/` and its tests in `FVM/Tests/Core/`, and
each {ref "libraries"}[library] `R` has its modules in `FVM/Libraries/R/`, its tests in
`FVM/Tests/R/` and its validation, if it has one, in `FVM/Validations/R/`. `scripts/` holds the
_gates_, scripts that fail a change that breaks a rule
({ref "maintaining-checking-a-contribution"}[Checking a contribution]). Three conventions of that
layout have reasons worth knowing.

- *Mirrored paths.* `FVM/Tests/Core/Machine/Frame.lean` tests `FVM/Core/Machine/Frame.lean`, so a
  module's tests are found from its name, and the layer gate
  ({ref "maintaining-layers-and-imports"}[Layers and imports]) gives a test the layer of the module
  it mirrors.
- *Aggregators.* An _aggregator_, or umbrella, module, such as `FVM/Core.lean` or
  `FVM/Core/Machine.lean`, imports its submodules. `lake build` builds only what the roots of the
  package's libraries import, so a module that its aggregator leaves out is never built, except by
  the axiom gate, which builds every module ({ref "maintaining-what-the-build-does-not-catch"}[What
  the build does not catch]). The aggregators of the layers and the roots of the libraries are also
  a language's entry modules, the modules it imports FVM through: their names change only as a
  public declaration's does, listed with its replacement by the release that changes it, so that the
  modules beneath them may move
  ({ref "building-a-language-which-libraries-a-language-picks"}[Which libraries a language picks]).
- *Frozen modules.* `FVM/Core/Order.lean` and `FVM/Core/Iter.lean` define the loop operator
  {name}`FVM.iter` and the order facts behind it. Every layer builds on them, so a change to them is
  a change of its own, reviewed for its effect on every layer, never part of another change.

# Layers and imports
%%%
tag := "maintaining-layers-and-imports"
%%%

A module imports only its own layer and lower ones, so each layer builds and is checked without the
higher ones, and a reviewer can read the layers from the lowest up, in the order that
{ref "core"}[The core] presents them. Lake does not enforce the rule: an upward import builds, since
Lake builds whatever a module imports, and shows only when a layer is used without the higher ones.
The _layer gate_, `scripts/layers.py`, makes the rule a check, tests included. Its rules list the
layers, lowest first, and it reports a module that matches none, so that a new tree of modules gets
its place in the order.

A layer is a folder of `FVM/Core/` with its aggregator, apart from the base layer, which is three
modules at the root of `FVM/Core/`.

Within the trace layer, the _event steps_, the modules whose names start with `FVM.Core.Trace.Step`,
are lower than the rest of the layer. They are about lists of events and use no monad
({ref "trace-layer-event-steps"}[Event steps]), so a language that builds an event step uses them
without the {ref "bases-the-trace-base-t"}[trace base], and the gate gives them a rule of their own
to keep it so.

Within the effects layer, `FVM.Core.Effects.Oracle` imports only `Std.WP`, so the choice layer's
decoders, which import only it, build without the semantic monad and work over any base.

The chapter {ref "bases"}[The bases] follows no layer: it compares three bases whose code is spread
over the layers. The instances of {name}`Option` and of the log base sit with the type classes they
implement, in several layers, and those of the trace base sit with it, in the trace layer. So a
reader looks for an instance of {name}`Option` or of the log base beside its type class, and for one
of the trace base beside the base; a new base keeps its own instances where it is defined
(`CONTRIBUTING.md`).

# Libraries and imports
%%%
tag := "maintaining-libraries-and-imports"
%%%

A _library_ is a part of FVM that a language built on FVM need not use, beside the core, which every
such language uses ({ref "libraries"}[Libraries] gives the criterion): it builds on some of the
core's layers, on earlier libraries, or on none, and the core never imports it. `CONTRIBUTING.md`
gives its layout and its import rules, which the layer gate checks against its table of libraries,
`LIBS`, one row per library. Each rule protects something:

- the core, its tests included, imports no library, so that every layer builds and is checked
  without the libraries;
- a library imports only the packages that its row names, the core up to the layer it names, and
  the libraries it names, each listed earlier in the table, so that one row states all that the
  library depends on and the table is an order of the libraries;
- a library's tests may also import the modules, not the tests, of the earlier libraries that its
  row names for its tests alone (`test_libs`), for a comparison the library itself does not need,
  so that a test may check the library against another without the library depending on it;
- only the test driver `AllTests.lean`, which `lake test` runs, imports a library's validation, so
  that the recorded verdicts are checked with the tests and no test depends on an experiment;
- only a library's _meta modules_, the few that use Lean's meta-programming API, import `Lean`,
  with their counterparts in the tests and the validation, so that this use stays in named modules,
  and only they and the library's umbrellas import a meta module, so that no other module loads
  `Lean` through a library. A module may still load it through the core, whose tactics import it.

A language built on FVM has a row of its own, which it keeps in its package and checks there
with the same gate ({ref "building-a-language-checking-what-a-language-imports"}[Checking what a
language imports]), so the gate's own table of languages, `LANGS`, is empty. FVM's side of the
language's rules is that nothing in FVM imports a language, the test driver included, so that FVM
builds and is checked without any language, and `lake test` checks FVM alone: each language runs
its own tests, against the version of FVM that it requires.

The core needs an order between its layers so that each builds alone; a library is built and checked
whole, so the gate checks no order inside it, and Lean refuses import cycles. Where an order matters
inside a subject, the subject is split into libraries: the execution graphs and the graph models are
two Concurrency libraries, listed before the pool, so that the graph models, and a library built on
them such as the weak memory models, stay independent of the pool.

A library's own declarations sit in its namespace, such as `FVM.Memory.WeakModels`, apart from the
core's names; the five Concurrency libraries declare in one namespace, `FVM.Concurrency`. A
declaration that extends a type of the core or of an earlier library and is called with dot notation
keeps that type's namespace instead, so that dot notation finds it, as some lemmas of the weak
memory models about execution graphs do, in `FVM.Concurrency`. A group of libraries shares a folder
in each part of `FVM/` that its libraries have, but has no module of its own. The Memory libraries,
`Memory.WeakModels`, `Memory.Races`, `Memory.Binding` and `Memory.Product`, also share a namespace
prefix, `FVM.Memory`, the memory layer's, and add to it only what extends the layer's types.

## Adding a library
%%%
tag := "maintaining-adding-a-library"
%%%

A new library changes several places in one change: its code and tests, `lakefile.toml`, `LIBS`,
the test driver, its chapter of this manual and its section of the {ref "credits"}[Credits];
`CONTRIBUTING.md` lists them. The gates make a library added in part fail rather than go
unchecked: the layer gate compares `LIBS` with `lakefile.toml` and `AllTests.lean`, and the
citation gate fails until the chapter and the Credits section that the library's comments cite
exist.

# Checking a contribution
%%%
tag := "maintaining-checking-a-contribution"
%%%

`CONTRIBUTING.md` gives the commands. `scripts/check.sh` runs eight checks, each for a reason:

:::table +header
*
  * check
  * why
*
  * `build`
  * A warning fails the build, so a `sorry` written in the source fails it, unless a `#guard_msgs`
    consumes its warning, which the hygiene gate refuses, and so does a public definition, structure
    or inductive type of the core or of a library without a docstring, since `lakefile.toml` turns
    on Lean's `linter.missingDocs` for them: the `Reference` parts of this manual render those
    docstrings. A `sorry` that Lean adds without a warning passes; the axiom gate catches it (next
    section).
*
  * `cases`
  * The `#guard_case`s run in a compiled runner, not in the build, so a failing one is caught only
    by running it ({ref "test-kit"}[The test kit]). Building the runner runs the lint of its
    imports, which reports a definition that would compute at every start.
*
  * `package`
  * The build has FVM at the root of its workspace, built from the working tree, while a language
    requires FVM from Git, as a dependency, with only the files of a commit
    ({ref "building-a-language-a-languages-repository"}[A language's package]). A project outside
    the repository does the same, from a commit of the working tree under `.gitignore`, at a commit
    and at the tag of FVM's version, and builds a module that imports a layer of the core and a
    library.
*
  * `axioms`
  * Every constant uses only the _standard axioms_ {name}`propext`, {name}`Classical.choice` and
    {name}`Quot.sound`, which catches what the build cannot see (next section).
*
  * `layers`
  * Lake does not check that imports follow the layers and the libraries' rows
    ({ref "maintaining-layers-and-imports"}[Layers and imports],
    {ref "maintaining-libraries-and-imports"}[Libraries and imports]).
*
  * `hygiene`
  * A diff shows only real changes, with no whitespace noise; and the manual's toolchain is FVM's,
    so that its examples elaborate as the code does.
*
  * `citations`
  * Lean does not read comments, so a renamed heading would leave its citations pointing nowhere
    ({ref "maintaining-docstrings-and-citations"}[Docstrings and citations]).
*
  * `self-tests`
  * Each gate still fails on the violations it exists to catch, so that its "ok" means something.
:::

## What the build does not catch
%%%
tag := "maintaining-what-the-build-does-not-catch"
%%%

Five holes pass `lake build --wfail` without a warning:

- `native_decide` and `bv_decide` add an axiom that trusts the compiler;
- a declared `axiom` builds silently;
- an error that `#guard_msgs` expects is consumed, yet Lean has already added the failed
  definition, closed by `sorry`;
- a module that no root imports is never built;
- a declaration added without the kernel's check, under `set_option debug.skipKernelTC true`,
  builds silently.

The third case looks like this. The block elaborates with no error and no warning, yet `broken`
exists, and depends on {name}`sorryAx`:

```lean
namespace Maintaining

-- `noncomputable`: otherwise the definition is compiled, and the program that renders this
-- manual runs its `sorry` when it starts.
/-- error: Unknown identifier `undefinedName` -/
#guard_msgs in
noncomputable def broken : Nat := undefinedName

/-- info: 'Maintaining.broken' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms broken

end Maintaining
```

So a test that shows a definition failing elaborates it inside
{name Lean.withoutModifyingEnv}`withoutModifyingEnv`, which leaves no constant behind.

The _axiom gate_ closes them for every named declaration. It reads every module of the core, the
libraries, their tests and validation, imported by a root or not, replays every constant through
the kernel, so a declaration that skipped the kernel fails, and asks which axioms each constant
depends on. It picks constants by the module that defines them, so private and auxiliary names are
checked too, and it fails if two modules define one name, if it checked no constant or if a module
did not load. An `example` leaves no constant, so a `native_decide` inside one escapes it, and so
does a `sorry` whose warning a `#guard_msgs` consumes: the hygiene gate reads the Lean text, outside
comments and strings, for `native_decide`, a `decide` configured to evaluate natively, `bv_decide`,
`debug.skipKernelTC`, `admit`, `sorryAx` and `debug.byAsSorry`, and for a `#guard_msgs` that expects
the warning of a `sorry` or drops warnings or errors.

The gate also lists, without failing on them, the constants that a build trusts without proof. An
`opaque` constant, declared so, made by a `partial def` or set by `initialize`, uses no axiom, yet
no proof can unfold its value, so a theorem about it holds of every value of its type. An
`@[extern]` or `@[implemented_by]` constant has compiled code, which `#eval` and `#guard` run, that
is not the definition the proofs see. The gate lists each with its module and how it is trusted, so
that a reader of a theorem or a test sees what rests on such constants. It does not fail on them,
since FVM's own tactics are written with partial definitions and keep their tables and options
through `initialize`.

The gate covers the tests too, because a test closed by an axiom shows nothing. That is why no
module, test or not, uses `native_decide` or `bv_decide`.

## Why the gates test themselves
%%%
tag := "maintaining-why-the-gates-test-themselves"
%%%

A gate that matches nothing passes every change, and its "ok" looks like a real one. So each gate
has a _self-test_: it plants violations in a temporary directory, checks that it fails on each for
the planted reason, and checks that it passes a clean module.

The layer gate plants upward imports, the hygiene gate one violation of each kind, and the citation
gate citations of a missing chapter or heading. The axiom gate plants a `sorry` in a private
definition, a declared axiom, a `sorry` in a module that its root does not import, a name that two
modules define, a declaration that skipped the kernel, a `native_decide`, and forged, unlisted or
stale `bv_decide` certificates; it checks that a module with each way of trusting a constant
without proof passes and is listed, and gates language packages from their `layers.toml`. The
hygiene gate plants each proof escape in an `example`, which the axiom gate cannot see, and the same
names in comments and strings, which must pass.

# What the tests check
%%%
tag := "maintaining-what-the-tests-check"
%%%

A proved property needs no test. The tests check what the proofs cannot:

- *A definition computes what is intended*, since a theorem can be true of the wrong definition. A
  `#guard` runs it on concrete inputs.
- *A theorem can be used*, since a theorem whose hypotheses nobody can meet is useless. An
  `example` that applies it at a concrete monad shows that the hypotheses can be met, and that
  instance search, and `vcgen` for a specification, find what it needs.
  `FVM/Tests/Core/Iteration/Fuel.lean`, for instance, applies {name}`FVM.iter_eq_some_of_iterFuel`
  at {name}`Option` to a concrete step, its hypothesis proved by `decide`.
- *Lean still behaves as a module assumes.* A `#guard_msgs` pins a behaviour of Lean, so an upgrade
  that changes it fails a test. `FVM/Tests/Core/Iteration/TryCatchRejected.lean` pins that
  `partial_fixpoint` rejects a recursive call under an error handler unless the lemmas of
  `FVM.Core.Iteration.Combinators` are imported. Once Lean accepts it, the test fails, and that
  module can go.
- *Compiled code updates in place, or builds a value once, where a module relies on it*, which no
  theorem can say, since compiled code is not in the logic. An `#eval` under `#guard_msgs` reads
  the address of a value before and after each update: a value updated in place stays where it
  was, if it has room to grow, and a copy moves. A value built once gives the same address at two
  reads, and a value built again at each read gives two. An address is not a value of the logic,
  so the probe is `unsafe` code, which only `#eval` runs and no definition or theorem uses; it adds
  no axiom. `FVM.Tests.Core.Trace.Exec` checks it for the run loop,
  `FVM.Tests.Core.Memory.InPlace` for a request's form in place,
  `FVM.Tests.Concurrency.Pool.Run.InPlace` and `FVM.Tests.Concurrency.Pool.Run.InPlace.LetterFirst`
  for the pool's runs in place, and
  `FVM.Tests.Concurrency.Pool.Basic` and `FVM.Tests.Concurrency.Pool.Replay` for the threads'
  oracles of a pool replay, each built once
  ({ref "building-a-language-running-fast"}[Running fast]).

The _test rule_ follows from what a test is for: each module has a test module, at the mirrored
path, unless another test module already exercises it, since one test of a definition or theorem
is enough. `FVM/Tests/Core/Iteration/Laws.lean`, for instance, covers `FVM.Core.Order` and
`FVM.Core.Iter`, which have no test module of their own.

A check that is too heavy for the build's interpreter, a long run of a machine for instance, moves
to a compiled runner by one word, `#guard` to `#guard_case`
({ref "test-kit"}[The test kit]), in a module that the runner imports, which the layer gate checks,
and whose definitions without arguments are light, which the runner's lint checks; the runner then
runs in the gate, since the build no longer runs the check.

# Tests and validation
%%%
tag := "maintaining-tests-and-validation"
%%%

FVM checks its code in two ways, kept apart. _Regression tests_ check that the code still does what
it did: they are fast, need nothing but Lean, and run in every build and every gate. _Validation_
checks the code against a reference independent of it, tables that a script computes from a
standard's text, an independent tool or a running kernel, and grounds the trust that the semantics
agrees with that reference on the cases run; for the operating system, that the kernel readings
the library's rows follow agree with it. Its _experiments_ need tools outside Lean (Python, herd7
and Dat3M, a Linux machine), so they run apart, and their results are recorded.

What separates the two is whether reproducing an expected value needs a tool to run again. A value
written by hand into a test leaves it a regression test, even when it comes from a standard's text
or the source of another implementation.

The build and the gate check the recorded verdicts and never run an experiment, so they stay fast
and need no outside tool. For IEEE floating point and the weak memory models they run the library
on every recorded case; for the operating system they check the system-call and error numbers,
`MAX_RW_COUNT` and the record layouts against the recorded ones, and each recorded case whose
answer a kernel reading fixes against that answer (the eight clock-id cases that a reading leaves
to the configuration are only checked to be recorded), and the tests check the library's rows
against the same readings. The scripts of the first two write their results and the Lean modules
generated from them into the repository, so a rerun shows in `git diff`; the operating system's
probe prints its output, which is copied whole into `FVM.Validations.OS.Recorded`.

Three libraries have a validation: {ref "ieee-float"}[IEEE floating point], against reference
tables that `FVM/Validations/IEEEFloat/scripts/gen.py`, a model of IEEE 754-2019 on exact
rationals written independently of the library, computes; {ref "graph-models"}[Weak memory
models], against the verdicts of two independent tools on C11 litmus suites
({ref "graph-models-the-litmus-suite"}[The litmus suite]), and of herd7 on mixed-size tests; and
{ref "os"}[Operating system], whose system-call and error numbers, record layouts and cases of
eight of its nine kernel readings a native probe checked on a running Linux 6.18.63, near the
pinned v6.18.66 ({ref "os-kernel-readings"}[Kernel readings]). The operating system's script that
compares the library's constants and kernel readings with the kernel's source at a tag records no
result: it reports where a new tag must be read again. `CONTRIBUTING.md` says where the scripts
that rerun the experiments are, and each script's docstring or README says how to run it.

# Code names
%%%
tag := "maintaining-code-names"
%%%

A new declaration's name spells out the term that the {ref "glossary"}[Glossary] defines for its
concept: {name}`FVM.Concurrency.MoveFault` is a _move_ that ends in a _fault_,
{name}`FVM.Concurrency.ThreadStalled` a thread that is _stalled_, {name}`FVM.Memory.LensDisjoint`
two _disjoint lenses_. A reader who has learned the Glossary then reads a signature without a key,
and the Glossary's `Declaration:` and `Declarations:` lines lead from a term to its code.

A few abbreviations stay, because their layers write them in nearly every signature. The table
decodes each one: what it stands for, the Glossary's term, and an example, written with the
declaration's own type variables, which its docstring explains. A new name uses only the
abbreviations of this table, and a new abbreviation comes with a new row (`CONTRIBUTING.md`,
"Names"). Older names that abbreviate otherwise, such as {name}`FVM.FrameSem` for the _frame
semantics_ and {name}`FVM.Memory.LTriple` for the _local triple_, keep their names until a change
renames them.

:::table +header
*
  * name
  * stands for
  * Glossary term
  * example
*
  * {name}`FVM.SemB`, {name}`FVM.SemT`, {name}`FVM.SemM`, {name}`FVM.LogM`
  * the semantics over a base, over the trace base, with the oracles, over the log base
  * _`SemB`_, _`SemT`_, _semantic monad_, _`LogM`_
  * `SemM ε σ E`
*
  * {name}`FVM.T`, {name}`FVM.TStep`
  * the trace base; a step that emits events
  * _trace base_, _event step_
  * `TStep E S R`
*
  * {name}`FVM.MState`
  * a machine state
  * _configuration_
  * `MState C Fr R`
*
  * {name}`FVM.Orc`
  * the two oracles, internal and environment
  * _oracle_
  * {name FVM.Orc.int}`o.int`
*
  * {name}`FVM.SemM.Assn`, {name}`FVM.SemM.EPost`
  * an assertion on oracles, state and history; an exception postcondition
  * _assertion_, _exception postcondition_
  * `EPost ε σ E`
*
  * {name}`FVM.BindAdm`
  * bind is admissible
  * _`BindAdm`_
  * `BindAdm Option`
*
  * `…_wf`, `…WF`: {name}`FVM.iter_total_wf`, {name}`FVM.LoopMeasureWF`
  * after a total rule's name: with a measure in a well-founded order (`wf`, as in Lean's
    {name}`WellFounded`); after a structure's name, its well-formedness, as `Wf` below;
    {name}`FVM.Measure.lexNat_wf`, a proof of well-foundedness
  * _well-founded form_
  * `iter_total_wf hwf I μ`
*
  * {name}`FVM.Measure.lexNat`
  * the lexicographic order on pairs of natural numbers (`lex`, as in Lean's {name}`Prod.Lex`)
  * _lexicographic order_
  * `Measure.lexNat.rel (a₁, b₁) (a₂, b₂)`
*
  * {name}`FVM.Memory.MProp`
  * a memory proposition: an assertion on owned memory
  * _assertion_
  * `MProp Blk Loc Cell Info`
*
  * {name}`FVM.Memory.SAssn`, {name}`FVM.Memory.SEAssn`
  * a state assertion: an `MProp` that may also read the oracles, the state and the history; a
    state error assertion, which reads the error, the state and the history
  * _assertion_, _error assertion_
  * `SAssn Blk Loc Cell Info σ E`
*
  * {name FVM.Memory.MemModel.Wf}`Wf`
  * well-formed: the memory model's invariant ({name}`FVM.Concurrency.Graph.Wf` is a graph's
    well-formedness)
  * _invariant of a memory model_
  * `Wf (L.get s)`
*
  * {name FVM.Memory.MemModel.GRel}`GRel`
  * the relation on the global part: how a request may move it
  * _rely_
  * `GRel (μ := μ) g g'`
*
  * {name}`FVM.Memory.EJoin`
  * the join of two entries
  * _entry_
  * `EJoin a b r`
*
  * {name}`FVM.Memory.LocalG`
  * locality under a guard
  * _guarded locality_
  * `LocalG μ o G pre post G' fails`
*
  * {name}`FVM.Memory.IOut`
  * an outcome of the induced action
  * _induced action_, _response_
  * `IOut β Γ Err R`
*
  * {name}`FVM.Memory.ThPres`
  * a step that preserves the thread's state
  * _thread's state_
  * `ThPres LT x`
*
  * {name}`FVM.Memory.Low`
  * a request lowered to the whole memory
  * _lowering_
  * `Low Op τ β`
*
  * {name}`FVM.Memory.Perm`, {name}`FVM.Memory.Res`, {name}`FVM.Memory.Frag`
  * a fractional permission; a resource; a fragment of one, a map to permissions and values
  * _permission_, _resource_, _fragment_
  * `Res Blk Loc Cell Info`
*
  * {name}`FVM.Concurrency.Tid`
  * a thread id
  * _spawn tree_
  * {name FVM.Concurrency.Tid.child}`t.child n`
*
  * {name}`FVM.Concurrency.Thr`, {name}`FVM.Concurrency.Cfg`
  * a thread's entry; a pool configuration ({name}`FVM.FrontendKit.Cfg` is a control-flow graph)
  * _pool configuration_
  * `Cfg σ μ E C R`
*
  * {name}`FVM.Concurrency.POrc`
  * the pool's oracle: one `Orc` per thread and the scheduler's answers
  * _oracle_
  * {name}`FVM.Concurrency.POrc.ofSeed`
*
  * {name}`FVM.Concurrency.Ev`, {name}`FVM.Concurrency.PoolEv`
  * an event of the pool tagged with its thread (`Tid × PoolEv E M`); the event itself
  * _event_
  * `Ev E M`
*
  * {name}`FVM.Concurrency.MoveT`
  * what a move answers, in the trace base `T`
  * _move_
  * `MoveT σ μ ε E C R M`
*
  * {name}`FVM.Concurrency.Out`
  * how a pool run ends, with its configuration ({name}`FVM.IEEEFloat.Out` is a _flagged value_)
  * _run_, _fault_
  * `Out σ μ ε E C R`
*
  * {name}`FVM.Concurrency.Bar`, {name}`FVM.Concurrency.BarReq`, {name}`FVM.Concurrency.BarArr`,
    {name}`FVM.Concurrency.BKey`
  * a barrier object, a barrier request, an arrival as the barrier reads it (`Arr`: an arrival), the
    key of an arrival
  * _barrier_, _pool request_, _arrival key_
  * `BarReq C`
*
  * {name}`FVM.Concurrency.Rdv`, {name}`FVM.Concurrency.RdvReq`, {name}`FVM.Concurrency.RArr`,
    {name}`FVM.Concurrency.RSlot`
  * a rendezvous object, a rendezvous request, a pending arrival at a rendezvous, a rendezvous slot
    (`R`, `Rdv`: a rendezvous)
  * _rendezvous_, _pool request_, _pending_, _slot_
  * `RdvReq C`
*
  * {name}`FVM.Concurrency.PhInv`, {name}`FVM.Concurrency.BarAcct`
  * the phase invariant and the barrier accounts: the slots agree with the barriers
  * _slot_, _phase_
  * `BarAcct S b o`
*
  * {name}`FVM.Concurrency.PAgree`, {name}`FVM.Concurrency.KAgree`
  * two pool states agree on a thread; two configurations agree on a thread or at a key
  * _blind program_, _key_
  * `PAgree p s s' x`
*
  * {name}`FVM.Concurrency.Perms`
  * the join permissions a thread holds
  * _join permission_
  * `Perms X`
*
  * {name}`FVM.Concurrency.PostUB`, {name}`FVM.Concurrency.PostUB.Reach`
  * what follows undefined behaviour (UB): the pool's reaction to a fault, and reachability under it
  * _post-UB rule_
  * `PostUB.Reach .arb p po k₀`
*
  * {name}`FVM.Concurrency.SameCommon`, {name}`FVM.Memory.Binding.Binding.CommonPo`
  * the common-thread order: two run logs with the same one; a log whose labelled entries about a
    common thread are in program order (`…Via`: along a relation; `…Dep`: about a common index)
  * _common-thread order_, _common-thread re-ordering_
  * `SameCommon L L'`
*
  * {name}`FVM.Concurrency.ThreadAuto`, {name}`FVM.Concurrency.ThreadAuto.Births`
  * an automaton with data over one thread's events (`Auto`: automaton); the tags its states give
    the threads a thread creates
  * _automaton with data_, _births_
  * `ThreadAuto (PoolEv E M) Q`
*
  * {name}`FVM.Concurrency.PSpec`, {name}`FVM.Concurrency.SSpec`
  * a pool specification; a simple one, whose assertions read only the owned memory
  * _pool specification_
  * `PSpec p X K`
*
  * {name}`FVM.Concurrency.PInv`, {name}`FVM.Concurrency.PGhost`
  * the pool invariant; the pool's ghost component
  * _pool invariant_, _ghost component_
  * `PGhost X σ μ E C R Blk Loc Cell Info`
*
  * {name FVM.Concurrency.Prog.L}`Prog.L`, {name FVM.Concurrency.ThreadSem.F}`ThreadSem.F`
  * the lens onto the shared memory; the frame semantics
  * _lens_, _frame semantics_
  * `p.L.get s`
*
  * {name FVM.Concurrency.PSpec.S}`PSpec.S`, {name FVM.Concurrency.PSpec.Inv}`Inv`,
    {name FVM.Concurrency.PSpec.Post}`Post`, {name FVM.Concurrency.PSpec.Wt}`Wt`,
    {name FVM.Concurrency.PSpec.QE}`QE`, {name FVM.Concurrency.PSpec.D}`D`,
    {name FVM.Concurrency.PSpec.G}`G`
  * the shared resource; the assertion of a running thread (not an invariant), of a finished
    thread, of a waiting thread; the error assertion; the divergence postcondition; the guarantee
  * _shared resource_, _assertion_, _wait_, _error assertion_, _divergence postcondition_,
    _guarantee_
  * `sp.Wt i x v w`
*
  * {name}`FVM.Concurrency.Lab`, {name}`FVM.Concurrency.Eid`
  * an event label; an event's name: its thread and its index among the thread's events
  * _event label_, _execution graph_
  * `Lab Md X V O`
*
  * {name}`FVM.Concurrency.Rel`
  * a relation on events
  * _execution graph_
  * `Eid → Eid → Prop`
*
  * {name}`FVM.Str`, {name}`FVM.Concurrency.IG`, {name}`FVM.Concurrency.PG`
  * a partial stream; a possibly infinite graph; a partial graph, each thread's partial stream
    of nodes
  * _partial stream_, _possibly infinite graph_
  * {name}`FVM.Concurrency.IG.ofGraph`
*
  * {name}`FVM.Concurrency.RE`, {name}`FVM.Concurrency.Ax`
  * a relational expression; an axiom of a model
  * _relational language_
  * `Ax Md X V O`
*
  * {name}`FVM.Concurrency.Check.mkG`, {name}`FVM.Concurrency.Check.ev`,
    {name}`FVM.Concurrency.Check.evS`, {name}`FVM.Concurrency.Check.evAt`,
    {name}`FVM.Concurrency.Check.bmat`, {name}`FVM.Concurrency.Check.IR`
  * a graph made from lists; the evaluation of an expression on listed events, as rows of bits
    (`…Ok`: its closures pass the check), and its form that computes a static subexpression (one
    that reads labels only) on the threads alone, so that the kernel evaluates it once for every
    graph with these threads (`S`); the event at an index; a bit matrix (`b…`: an operation on
    rows of bits, such as {name FVM.Concurrency.Check.bseq}`bseq` and
    {name FVM.Concurrency.Check.bclo}`bclo`, sequence and transitive closure); the relation of a
    bit matrix on indices
  * _execution graph_, _relational language_
  * `ev Gs G coB evs e`
*
  * {name}`FVM.Memory.Races.HbRun`, {name}`FVM.Memory.Races.VClock`
  * happens-before along a run; a vector clock
  * _happens-before_, _clock_
  * {name}`FVM.Memory.Races.hbPairs`
*
  * {name}`FVM.OS.OSOps`, {name}`FVM.OS.Spec`
  * the operating system (`OS`: the library and its namespace); what an instance supplies to run
    it (`…Ops`: operations, as {name}`FVM.SyncObjects.QueueOps` names the wait queue's); a kernel
    critical section's specification (`Spec`, as in `PSpec`)
  * _kernel location_
  * `OSOps ε σ E μ P X`
*
  * {name}`FVM.OS.Errno`, {name}`FVM.OS.Stat`, {name}`FVM.OS.Sigset`, {name}`FVM.OS.Siginfo`,
    {name FVM.OS.Credentials.euid}`Credentials.euid`,
    {name}`FVM.OS.Linux.X86_64.ErrorNumber.EBADF`,
    {name}`FVM.OS.Linux.X86_64.SystemCall.exit_group`
  * a name of Linux's interface as Linux spells it (a type, a field, a system call, a constant):
    character for character, except that a C type takes Lean's case and drops its `_t`
    (`sigset_t`: `Sigset`), and a field drops the C prefix that its structure replaces
    (`st_nlink`: {name FVM.OS.Stat.nlink}`Stat.nlink`); the namespace `X86_64` is Linux's `x86_64`
  * none: Linux's names, not FVM's terms
  * {name FVM.OS.Stat.nlink}`st.nlink`
:::

Four suffixes mark a form of a concept rather than abbreviate it:

* `Bare`: the form on the bare state, whose language state is the memory alone
  ({name}`FVM.Memory.LTripleBare`, {name}`FVM.Memory.memOpBare`).
  The form through a lens, which a language writes in every specification, has the plain name.
* `T` on a memory-layer name: the threaded form, which also reaches the running thread's state
  ({name}`FVM.Memory.memOpT`, {name}`FVM.Memory.ViaRunT`). Elsewhere a final `T` is the trace
  base, as in {name}`FVM.SemT` and {name}`FVM.Concurrency.MoveT`, except in names taken from
  Lean's transformers (`exceptT`, `readerT`, `stateT`).
* `J` in `Concurrency.Pool`: the form under any _judge_ `J`, over the runs with silenced threads
  ({name}`FVM.Concurrency.ReachJ`, {name}`FVM.Concurrency.ReportsJ`). In the memory layer's
  {name}`FVM.Memory.KeepsJ` it names the joint invariant `J`, and in the graphs and models and the
  weak memory models the form among joint sources ({name}`FVM.Concurrency.Graph.NoTearJ`,
  {name}`FVM.Memory.WeakModels.RC11.catJ`).
* `B` on the name of a proposition or a relation: the Boolean that decides it
  ({name}`FVM.Concurrency.Check.wfB` decides {name}`FVM.Concurrency.Graph.Wf`,
  {name}`FVM.Concurrency.Check.consB` a model's consistency, {name}`FVM.Concurrency.RE.poStepB`
  the immediate program-order edges). In {name}`FVM.SemB` the `B` is a base.

Two more rules of `CONTRIBUTING.md` have reasons. A declaration about a type sits in that type's
namespace, such as {name}`FVM.Concurrency.Cfg.init`, so that dot notation finds it. The types of the
libraries `Concurrency.Pool`, `Concurrency.PoolLogic` and `Concurrency.PoolGraph` take the type
parameters of one central type, each type the ones it has, in the central type's order: the pool
program {name}`FVM.Concurrency.Prog` has `σ μ ε E C R M`, and a pool configuration `Cfg σ μ E C R`.
A statement that mentions several of these types then writes its variables in one order. As the
variables are distinct, an argument out of place is a type mismatch wherever the statement relates
two of these types.

# Docstrings and citations
%%%
tag := "maintaining-docstrings-and-citations"
%%%

`CONTRIBUTING.md` says what a docstring holds: the meaning, where the manual describes it, and why
the proof works. The docstring of {name}`FVM.iter_eq_some_iff` has the three, in that order:

```
Adequacy of fuel: the loop returns `r` iff some unrolling does
(docs: iteration layer, "FVM.Core.Iteration.Fuel"). The forward direction is fixpoint induction; its
motive is admissible because `some r` is maximal in the flat order.
```

A _citation_ `(docs: <chapter>, "<section>")` leads from the code to its explanation. It names a
chapter of this manual by its title, without a leading "The" and in lower case except for names
such as FVM: `iteration layer` for {ref "iteration-layer"}[The iteration layer]. So a reader finds
the chapter in the table of contents; `docs/README.md` lists these citation names. The citation
then names a section heading in that chapter, verbatim, because a heading is easy to search for,
whatever the HTML layout. Lean does not read comments, so the citation gate,
`scripts/citations.py`, checks every citation outside `docs/` against those names and the
chapters' headings. Many citations point to the {ref "credits"}[Credits] or to the `Reference` part
that ends each layer's and library's chapter, whose headings are module names, which rarely change;
the rest name a section of an explanation, and the gate fails when such a section is renamed and a
citation still names its old heading. A language's code cites this manual in a second form, with
the package's name first, `(fvm docs: <chapter>, "<section>")`, and its own manual in the first; the
same gate checks both from the language's folder, against the release of FVM it requires.

Two forms make docstrings of one kind read alike. A field's docstring is a lowercase fragment
that completes its name: the field {name FVM.Concurrency.Thr.id}`id` reads "id: the thread's id: …".
A module's main declarations open with a bold headline, such as `**A pool specification**`, so that
the module's Reference reads as its outline.

An idea taken from other work is credited twice: in the code, beside what it became, so that a
reader of the code sees where it comes from, and in the {ref "credits"}[Credits], which give the
full reference and say what FVM changed.

# Pitfalls
%%%
tag := "maintaining-pitfalls"
%%%

- *`vcgen` needs setup.* Import `Std.Tactic.Do`, and set `set_option experimental.vcgen true` in
  the module that runs it.
- *Name each case split once.* A continuation that splits on what a step returns (continue, leave,
  call, …) is one named function with `@[simp]` equations: {name}`FVM.kont` for loops, and
  {name}`FVM.bigK`, {name}`FVM.execK`, {name}`FVM.retK` and the like in the machine layer. So every
  statement about a continuation unfolds by the same equations, instead of by a `match` of its own.
  Follow the pattern in new code. The step postconditions of the Floyd rules are a deliberate
  exception: a `match`, the form `vcgen` produces.
- *Run a loop through an unrolling.* `decide` and `rfl` do not reduce a definition by
  `partial_fixpoint`, and the compiled code of {name}`FVM.iter` and {name}`FVM.callBig`, which
  `#guard` runs, does not return on a run that never ends. In a proof by `decide` or `rfl`, and on a
  run that may diverge, go through an unrolling
  ({ref "iteration-layer-running-a-loop-with-fuel"}[Running a loop with fuel]), and state
  divergence as a theorem.
- *Name the base.* The type class {name}`FVM.ResultView.Logic`, through which the program logic
  reads a result view ({ref "machine-layer"}[machine layer]), cannot infer the base monad `B` from
  the assertion types: write `ResultView.Logic.holds (B := B)`, `ResultView.Logic.le_iff (B := B)`,
  and `ResultView.Logic.total B`.
- *`#guard` on a view needs a concrete position type.* Instance search does not unfold
  {name}`FVM.ResultView.Pos`, so observe a view through a helper whose type states the positions,
  as the test module `FVM.Tests.Core.Machine.View` does. {name}`Except` has no {name}`DecidableEq`:
  compare through {name}`Except.toOption` or a {name}`Sum`.
- *`#guard` on the trace base.* `T E α` has no {name}`DecidableEq`, since a stream is a function:
  compare a halted run through {name}`FVM.T.toOption`.
- *A coinductive hypothesis.* On a hypothesis of a predicate defined with `coinductive`, such as
  {name}`FVM.TStep.SilentForever`, `obtain` and `rcases` fail ("is not an inductive datatype"), and
  `cases h with | next … => …` works.
- *A namespace hides the names around it.* A declaration named `LTriple.x` sees the names of
  `LTriple`, which hide the enclosing ones: in the statements of the rules declared after
  {name}`FVM.Memory.LTriple.memOp` ({name}`FVM.Memory.LTriple.memOpF`,
  {name}`FVM.Memory.LTriple.ofSpec`, {name}`FVM.Memory.LTriple.memOpK`), `memOp` is that rule, and
  the request is written `Memory.memOp`.
- *The manual fails at two moments.* At build, on a ```` ```lean ```` block that does not
  elaborate, or a ``{name}`FVM.x` `` or `{docstring FVM.x}` whose declaration is gone; warnings,
  such as a Lean line over 100 columns, do not fail it, so read its output. At render, on a
  `{ref "tag"}[…]` to a missing tag, or a duplicate tag: the HTML is still written, but the exit
  code is not zero.
- *A chapter built alone checks less.* A chapter builds alone, as `lake build FVMManual.Logic` in
  `docs/`, but the manual's root module imports every chapter, so two chapters that declare the
  same name build alone and fail together. Put a chapter's examples in a
  namespace of its own, as this chapter does with `Maintaining`.
