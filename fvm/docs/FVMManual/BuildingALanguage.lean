import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.Concurrency.Pool
import FVM.Libraries.Concurrency.PoolGraph
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Building a language on FVM" =>
%%%
tag := "building-a-language"
%%%

FVM gives languages one meaning of loops, calls, memory and threads, with the theorems about them
proved once. A language is a Lake package of its own, in a folder beside FVM's in FVM's repository
or in a repository of its own, built by people who need not change FVM's code or another language's,
while every language shares one FVM. This chapter says how: how a language's package requires FVM,
what the language supplies, which libraries it picks and how it checks what it imports, how its
definition runs fast, how a change that it needs in FVM's shared code reaches FVM, and how languages
keep in step with FVM as it moves on.

The chapter assumes {ref "ideas"}[The main ideas], which introduce the core's layers, the frame
semantics of a language's functions and the pool of threads. The main ideas end with
{ref "ideas-what-a-language-supplies"}[a list of what each layer and the Concurrency libraries ask
of a language], with the reasons, and each other library's chapter says what that library asks;
this chapter adds what building a language around those lists involves.

:::table +header
*
  * section
  * what it gives a language
*
  * {ref "building-a-language-a-languages-repository"}[A language's package]
  * FVM as a dependency at a version, the same in every build, moved when the language chooses
*
  * {ref "building-a-language-what-a-language-supplies"}[What a language supplies]
  * the kinds of parameters FVM takes, type classes, structures and plain functions, and where each
    is explained
*
  * {ref "building-a-language-where-a-languages-parts-go"}[Where a language's parts go]
  * a folder for each piece of a language, and the part of FVM that each uses
*
  * {ref "building-a-language-which-libraries-a-language-picks"}[Which libraries a language picks]
  * the libraries that each feature of a language calls for, and what each asks in return
*
  * {ref "building-a-language-checking-what-a-language-imports"}[Checking what a language imports]
  * which modules of FVM a language may import, and the command that checks it
*
  * {ref "building-a-language-checking-a-languages-axioms-and-citations"}[Checking a language's
    axioms and citations]
  * the gates of a language's axioms and of its citations of the manuals
*
  * {ref "building-a-language-a-toy-language-step-by-step"}[A toy language, step by step]
  * a small language from its `lakefile.toml` to a checked run, alone and with threads
*
  * {ref "building-a-language-running-fast"}[Running fast]
  * an interpreter that is the language's definition, updating its memory in place
*
  * {ref "building-a-language-changing-fvm-for-a-language"}[Changing FVM for a language]
  * what goes into FVM and what stays in the language, and how a change moves from one to the
    other
*
  * {ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]
  * the version of FVM a language states, renames that keep it building, how far it may fall
    behind, and languages used together
:::

# A language's package
%%%
tag := "building-a-language-a-languages-repository"
%%%

A language's proofs are checked against one FVM, and they hold for that FVM only: a renamed lemma
or a changed statement can break them. So every build of the language, on every machine and in its
continuous integration, must see the same FVM, and the language must move to a newer FVM when it
chooses, not when FVM changes. A language's package therefore requires FVM as a _dependency_ at a
fixed version, through Lake, Lean's build tool.

FVM's repository holds several Lake packages, one per folder: FVM's in `fvm/`, a language's beside
it, and an application's under `applications/`. A language's package there is as separate from FVM
as one in a repository of its own: it has its own `lakefile.toml`, manifest, toolchain file and
versions, and it requires FVM from Git at a version, as a project outside the repository does, not
through the folder next door. A requirement by path would build the language against whatever that
folder holds: every language would move whenever FVM changes, none could stay on a version, and a
project that requires the language would get the FVM of the language's commit rather than a version
of FVM.

FVM is the Lake package `fvm`, in the folder `fvm/` of its repository, whose tags `fvm-v<version>`,
such as `fvm-v0.6.0`, are FVM's versions; each package of the repository tags its versions with its
own name. A language's `lakefile.toml` requires FVM from Git, in that folder (`subDir`), at the tag
of a version:

```
[[require]]
name = "fvm"
git = "https://github.com/mistral/LLVeriM.git"
rev = "fvm-v0.6.0"
subDir = "fvm"
```

Lake clones the repository at that tag, records the commit in the language's `lake-manifest.json`,
and builds, when the language is built, the modules of FVM that the language imports and what they
import, nothing else. FVM's tests, its validation and this manual are not built, nor the other
packages of the repository, since no module of a language, its tests included, imports a test or a
validation of FVM
({ref "building-a-language-checking-what-a-language-imports"}[Checking what a language imports]). A
language that imports `FVM.Core.Machine` builds the machine layer and what it imports from the
lower layers; one that imports `FVM.Libraries.Concurrency.Pool` builds the pool, what it imports
from the core up to the memory layer, and one module of a library that the language need not pick,
`Concurrency.Graph.DropKind`: the type, shared by runs and execution graphs, that says whether a
pool event that may synchronise, such as a spawn, does ({ref "pool-layer"}[The pool]).

The language commits its `lake-manifest.json`. Every build checks FVM out at the commit recorded
there, whatever `rev` names, so the manifest is what keeps the builds the same; `rev` says where
`lake update` takes FVM next. A tag is the right thing for it to name:

- a branch moves, so a `lake update` that names no package, which moves every dependency, would
  move FVM too, to a commit that nobody chose;
- a commit's hash stays put but names no version and comes with no list of what changed; it suits
  a development branch
  ({ref "building-a-language-changing-fvm-for-a-language"}[Changing FVM for a language]);
- a copy of FVM in the language's package is a fork: a fix to FVM no longer reaches the language,
  and a fix made in the copy reaches no other language;
- a path, such as `path = "../fvm"` from a folder beside FVM's, names whatever is checked out
  there, which ties the language to FVM's working tree, as above.

A person who changes FVM and the language together on one machine points Lake at the local FVM
without changing what the language commits. A file `.lake/package-overrides.json` in the
language's folder, which Git ignores with the rest of `.lake/`, takes FVM from a path for every
build there:

```
{"schemaVersion": "1.3.0",
 "packages": [{"type": "path", "name": "fvm", "dir": "../fvm", "inherited": false}]}
```

`lake build --packages=FILE` does the same for one build. The language's `lakefile.toml` and
manifest still name the version, so deleting the file brings that version back, and `lake update`
ignores the file.

A new language's package starts with a copy of FVM's `lean-toolchain`, since FVM is checked at
that one version of Lean. When the language moves to a version of FVM with a newer toolchain,
`lake update` moves the language's `lean-toolchain` to the newest toolchain among the language's
own and its direct dependencies'. That is FVM's, unless another dependency asks for a newer one.
When two of them cannot be compared, such as a release and a nightly, Lake warns and leaves the file
as it is. FVM needs nothing but Lean's core library and `Std`, so Lake fetches nothing else.

FVM never moves a tag, so a version means one content forever. The tag's message, which
`git show fvm-v<version>` prints, lists each change since the previous version that may break a
language, with what to do about it: a declaration or entry module renamed, moved or removed with its
replacement, a statement, signature or definition changed, an instance or a `simp` lemma changed or
added, a new field, a new toolchain, and it ends with a table of the renamed declarations. To move,
the language sets `rev` to the new tag, runs `lake update fvm`, and follows the list.
Which changes raise which part of the version number, and when a version is made, are rules of
`CONTRIBUTING.md` ("Versions and tags").

Requiring FVM from Git at a tag, as a language does, is a route that FVM keeps working, and it
needs nothing from the language. Among FVM's own checks, the `package` stage of `scripts/check.sh`
builds a project outside the repository that requires FVM from Git, in its folder, first at a
commit and then at the tag of FVM's version, and imports a layer of the core and a library
({ref "maintaining-checking-a-contribution"}[Checking a contribution]). A change to FVM that breaks
that route fails there, such as one that makes the build need a file that `.gitignore` keeps out of
every commit: FVM's own build, from its working tree, finds the file, but a clone from Git lacks it.

# What a language supplies
%%%
tag := "building-a-language-what-a-language-supplies"
%%%

FVM depends on a language only through parameters that the language supplies. Most are of two
kinds, by what they depend on:

- *What a type fixes* is a _type class_: the facts that hold of a type whatever program uses it,
  such as the order on the language's monad or the operations of its memory. Lean's instance
  search finds the language's instance wherever the type appears, so the language does not pass it
  to each theorem.
- *What varies per program* is a _structure_: the meaning of one program, or a choice that differs
  between uses of the same types. The _frame semantics_ of a program's functions, the three
  functions that set up, run and resume one call ({ref "ideas-calls"}[Calls]), is one. It usually
  reads the program's functions, and one program has one frame semantics per setting, such as a
  budget, the most of a resource that a run may use
  ({ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics], rule
  1). The frame semantics of the settings differ in their functions but share their types, so an
  instance per type cannot hold them. The definitions and theorems that need a frame semantics take
  it as an argument.

A third kind is the plain _function_, such as an event step ({name}`FVM.TStep`,
{ref "trace-layer-event-steps"}[Event steps]), which takes a state to the events it emits and a next
state or a result. It has no laws and nothing about it is a fact of a type, so the theorems take it
as an argument, as they take a structure. An event step suits a language given by small steps,
whose runs the trace layer reads as sequences of steps. FVM also builds an event step from a frame
semantics over the trace base, the monad of runs that keeps their events
({ref "bases-the-trace-base-t"}[The trace base `T`], {name}`FVM.SemT.machineStep`), or over the
effects layer's semantic monad, whose runs draw their choices from an oracle, with the oracle fixed
({ref "effects-layer-the-semantic-monad"}[The semantic monad], {name}`FVM.SemM.machineStep`), so a
language that has such a frame semantics need not write one.

The main parameters, the layer or library that asks for each, and where each is explained. The rows
up to the memory layer's are the core's; the others come with the libraries that ask for them:

:::table +header
*
  * what the language gives
  * kind
  * asked by
  * explained in
*
  * the order and the program logic of its monad: {name Lean.Order.CCPO}`CCPO`,
    {name Lean.Order.MonoBind}`MonoBind`, {name}`FVM.BindAdm` and the others
  * type classes
  * the base, iteration and logic layers
  * {ref "background-what-each-layer-needs"}[What each layer needs]
*
  * the frame semantics of its functions, {name}`FVM.FrameSem`
  * structure
  * the machine layer
  * {ref "machine-layer-frames-and-primitives"}[Frames and primitives],
    {ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics]
*
  * an event step, {name}`FVM.TStep`
  * function
  * the trace layer
  * {ref "trace-layer-event-steps"}[Event steps]
*
  * where its state keeps the counters of the oracle's reads, {name}`FVM.HasTicks`
  * type class
  * the effects layer
  * {ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index]
*
  * its memory, {name}`FVM.Memory.MemModel`, with laws such as {name}`FVM.Memory.LawfulMemModel`
  * type classes
  * the memory layer
  * {ref "memory-layer-the-laws"}[The laws]
*
  * where its memory sits in its state, {name}`FVM.Memory.Lens`
  * structure
  * the memory layer
  * {ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]
*
  * the classifiers of its access modes, {name}`FVM.Concurrency.ModeClass`
  * type class
  * `Concurrency.Model`
  * {ref "graphs-and-models-access-modes"}[Access modes]
*
  * its threads as a pool program, {name}`FVM.Concurrency.Prog`, built from its frame semantics,
    as by {name}`FVM.Concurrency.ThreadSem.ofFrame`
  * structure
  * `Concurrency.Pool`
  * {ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations],
    {ref "pool-layer-a-frame-semantics-as-a-pool-program"}[A frame semantics as a pool program]
*
  * the accesses of each of its memory operations, {name}`FVM.Concurrency.MemEvents`
  * type class
  * `Concurrency.PoolGraph`
  * {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]
:::

Several of these come for free. Every monad built from {name}`ReaderT`, {name}`ExceptT` and
{name}`StateT` over {name}`Option` or the trace base has the type classes of the base, iteration
and logic layers ({ref "background-monads-built-from-transformers-that-have-every-instance"}[Monads
built from transformers that have every instance]). A language whose whole state is its memory
takes the identity lens, {name}`FVM.Memory.Lens.self`, whose component is the whole state. What a
language writes itself is its frame semantics; its memory's {name}`FVM.Memory.MemModel` instance,
if it uses the memory layer; for threads, its pool program, which it builds from its frame
semantics and a few functions of its own, usually with {name}`FVM.Concurrency.ThreadSem.ofFrame`,
as {ref "building-a-language-a-toy-language-step-by-step"}[the toy language] shows; and the
instances that its own types need for the layers and libraries it uses, such as where its state
keeps the counters or how its access modes are classified.

The classifiers of access modes, through which a graph model, a model that judges a run by its
execution graph ({ref "graphs-and-models"}[Graphs and models]), reads a language's modes, say of a
mode such things as whether its accesses are atomic. Only four have no default: whether a mode is
atomic, releasing, acquiring or sequentially consistent. The others default to a language that has
none of what they classify, or, for what a fence orders, to one whose fences only acquire, release
or are sequentially consistent, so a language sets only those it has
({ref "graphs-and-models-access-modes"}[Access modes]). One of them says whether two modes are
apart: their accesses do not act atomically together even when both are atomic. That apartness is
symmetric is a law of its own, {name}`FVM.Concurrency.ModeClass.ApartSymm`, which a mode type gives
when a theorem asks it, such as the symmetry of a race rule of the shape of C11, the memory model of
the 2011 C and C++ standards, under which two atomic accesses race only when their modes are apart
({ref "bindings-what-a-race-does"}[What a race does]). Without that law, the order of the two modes
matters: of a write and an access that reads from it, the libraries pass the write's mode first
everywhere, also where they decide whether the access acts atomically with that write
({ref "graphs-and-models-access-modes"}[Access modes]).

# Where a language's parts go
%%%
tag := "building-a-language-where-a-languages-parts-go"
%%%

A language's package mirrors FVM's layout: its code in a folder named after the language, its tests
and its validations, the comparisons with an outside reference, in that folder's `Tests/` and
`Validations/`, and its manual in `docs/` (`CONTRIBUTING.md`, "Language packages"). The manual
follows the repository's writing guide, `WRITING.md` at the top of the repository, which says what
a language's manual covers and in what order. Inside the code, each piece that the previous section
and the chapters of the layers and libraries ask of a language has a natural home. The table
recommends one folder for each, so that a reader who knows one language built on FVM finds a piece
of another where they would look for it, and each folder's imports show which parts of FVM it
builds on.

:::table +header
*
  * folder
  * what it holds
  * what it uses of FVM
*
  * `Syntax/`
  * the abstract syntax of programs
  * nothing: plain Lean types
*
  * `Frontend/`
  * the parser, the lowering to the abstract syntax, the checker
  * the library {ref "frontend-kit"}[`FrontendKit`]
*
  * `Value/`
  * values and their arithmetic
  * the library {ref "ieee-float"}[`IEEEFloat`], for floating point
*
  * `Memory/`
  * the memory model's instance, the layout of data, the access modes
  * the core's {ref "memory-layer"}[memory layer]
*
  * `Sem/`
  * the frame and thread semantics, the environment, the error classifier
  * the {ref "machine-layer"}[machine] and {ref "effects-layer"}[effects] layers
*
  * `Concurrency/`
  * for a language with threads: its graph model, race rule and binding
  * the {ref "concurrency-libraries"}[Concurrency] and {ref "memory-libraries"}[Memory] libraries
*
  * `Spec/`
  * the specifications of single instructions or statements, and the support of proofs about
    programs
  * the program logics and `lvcgen` ({ref "memory-layer-the-symbolic-executor"}[The symbolic
    executor])
:::

A language adds folders of its own beside these for what only it has. The layout is a
recommendation, which no gate checks.

# Which libraries a language picks
%%%
tag := "building-a-language-which-libraries-a-language-picks"
%%%

Every language builds on the {ref "core"}[core], and on a {ref "libraries"}[library] only for a
feature that it has. It picks a library by importing its root module, and Lake then builds the
library and what the library builds on. A sequential language picks none of the Concurrency
libraries, and its build does not compile them.

Libraries are of two kinds. Some compute on their own, and the language only calls them with its
choices: IEEE floating point takes a format and a rounding mode. Others are parameterised by what
the language supplies, as the core's layers are: the front-end toolkit declares the language's
programs from its program type, the pool runs the language's pool program, and the graph models of
the Concurrency libraries read the language's access modes through their classifiers.

A library `R` is imported as `FVM.Libraries.R`, such as `import FVM.Libraries.IEEEFloat`, and
declares mostly in the namespace `FVM.R`; the Concurrency libraries declare in `FVM.Concurrency`,
where two of the Memory libraries, `Memory.WeakModels` and `Memory.Binding` (not the core's memory
layer, `FVM.Memory`), also add definitions and lemmas about the Concurrency libraries' types. The
table pairs the features of a language with the libraries they call for, and links to the section of
each library's chapter that says what it asks:

:::table +header
*
  * a language that has
  * picks
  * and supplies
*
  * floating-point numbers
  * `IEEEFloat`
  * the format of each floating-point type, the rounding mode, and the choices the standard leaves
    to it ({ref "ieee-float-what-a-language-supplies"}[IEEE floating point, What a language
    supplies])
*
  * a front end that checks programs before giving them a meaning
  * `FrontendKit`
  * its parser and program type, its checker with its soundness proof, and the test of each
    certificate ({ref "frontend-kit-a-front-end-and-its-checker"}[The front-end toolkit, What a
    language supplies])
*
  * threads that share its memory
  * `Concurrency.Pool`, and `Concurrency.PoolLogic` to prove their programs
  * a pool program, built from its frame semantics as by
    {name}`FVM.Concurrency.ThreadSem.ofFrame` ({ref "pool-layer-using-the-pool-layer"}[Using the
    pool], {ref "pool-logic-using-the-pool-logic"}[Using the pool logic])
*
  * a graph model, which judges whole runs by their execution graphs
  * `Concurrency.Graph`, `Concurrency.Model` and `Concurrency.PoolGraph`; `Memory.WeakModels` for
    one of its models
  * the classifiers of its access modes, the accesses of its memory operations, and the keys that
    order its writes and say which write each read reads from
    ({ref "pool-graph-using-the-graph-of-a-pool-run"}[Using the graph of a pool run]); for one of
    the weak memory models, also the parameters that the model leaves to it, such as the initial
    value of each location ({ref "graph-models-what-a-language-supplies"}[Weak memory models, What
    a language supplies]); nothing for its unordered spawns, detaches, and arrivals and drops that
    synchronise with nothing: the graph records the order every run puts on them as causal edges,
    read off their labels, which every model of the libraries reads through the causal axiom
    ({ref "graphs-and-models-the-causal-order"}[Graphs and models, The causal order])
*
  * accesses wider than a location, such as a multi-byte access over byte locations
  * `Concurrency.Model`, for a check beside the model or the model's lift over accesses
  * the group of each access, read off its mode (for the lift, distinct for the accesses of one
    thread), and, for a check, each event's position in its access, also read off its mode, and the
    modes whose accesses must not tear ({name}`FVM.Concurrency.ModeClass.untorn`, by default the
    atomic ones); and which of
    four to use, by the table of
    {ref "graphs-and-models-accesses-wider-than-a-location"}[Graphs and models, Accesses wider than
    a location]: the lift for an instruction set, or no tearing, no tearing among joint sources or
    no tearing in coherence beside a per-location model
*
  * a rule for data races
  * `Memory.Races`, whose clock pass finds races along a run; `Memory.Binding` to prove what a
    program does under a model
  * for the first, a run log with its memory events, the classifiers of its access modes, how its
    locations meet, such as when two overlap, and which reads take their value from no write
    ({ref "races-what-a-language-supplies"}[Races along a run, What a language supplies]); for the
    second, a binding of its runs to a graph model ({ref "bindings-what-a-binding-is"}[Bindings,
    What a binding is]), and, for the theorems by which judging whole runs under truncation and
    judging in order report the same undefined behaviour, a program started with one thread that
    requests no barrier and no rendezvous and whose runs with undefined behaviour are closed under
    the re-orderings that keep each facet's order, a facet being a thread's own entry or the claim
    to join or detach it ({ref "pool-layer-common-thread-re-orderings"}[The pool, Common-thread
    re-orderings]); for runs that create barriers or rendezvous, the library gives only a
    re-ordering in order of each run that stops at its first fault, under conditions on the run,
    such as that the log order a re-ordering keeps closes no cycle with the graph's orders
    ({ref "bindings-from-whole-runs-to-runs-in-order"}[Bindings, From whole runs to runs in order])
*
  * a definition that leaves open what a faulting operation still did: whether its writes before
    the failed check stay, and whether an operation that is undefined behaviour whatever its
    oracle executed at all
  * `Concurrency.Pool`, for the exact verdict over the readings of a faulting move;
    `Memory.Binding`, for the exact safety judgement
  * for the first, the filters on a faulting move's events, `keep` without its writes and `drop`
    without its accesses ({ref "pool-layer-readings-and-the-exact-verdict"}[The pool, Readings and
    the exact verdict]); for the second, nothing beyond its binding: every proof of the safety
    judgement proves the exact one ({ref "bindings-the-exact-safety-judgement"}[Bindings, The exact
    safety judgement])
*
  * locks, condition variables, one-time initialisation, waits on a memory word that another
    thread's notify wakes, or heap storage that C's allocation functions reuse
  * `SyncObjects`
  * for the first three, its atomic accesses, its errors, its threads' owner codes and the layout of
    its objects, and, for locks and condition variables, to have more misuses reported, a registry
    of initialised objects; for waits on a word, the wait queue's rules and its queues' operations,
    the wait's read among them, with no errors or layout, and atomic accesses only if it builds that
    read from them or proves that the read is made of them; for heap storage, its view of block
    liveness, which of its blocks are heap blocks, and allocations that read the end of each heap
    block whose storage they reuse ({ref "sync-objects-what-a-language-supplies"}[Synchronisation
    objects, What a language supplies])
*
  * GPU kernels and their launches
  * `GpuKit`
  * the host's setup, its geometry, and controls; each level's strictness and exit order for its
    barriers and its rendezvous, which have no default; and each launched thread's step and
    bookkeeping ({ref "gpu-kit-what-a-language-supplies"}[GPU kernel launches, What a language
    supplies])
:::

A language imports FVM through its _entry modules_ only: `FVM.Core` or the umbrella of each layer it
uses, such as `FVM.Core.Machine`, and the root module of each library it picks, such as
`FVM.Libraries.Concurrency.Pool`, with a few lower modules, such as the trace layer's event steps,
that `CONTRIBUTING.md` ("Versions and tags") lists with them. Each umbrella and each library's root
imports every module of its layer or library, and their names change only as a public declaration's
do, listed with their replacement by the release that changes them
({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]). Any other module
may be renamed, moved, split or merged in a new version without notice. Importing a deeper module,
such as `FVM.Libraries.Concurrency.Pool.Run`, would build a little less of FVM, once per version,
and would tie the language to a path that FVM does not keep.
The libraries' own order, which library builds on which, is the table of
{ref "libraries"}[Libraries].

# Checking what a language imports
%%%
tag := "building-a-language-checking-what-a-language-imports"
%%%

A language's imports are what it depends on, and Lake checks no rule on them: it builds whatever a
module imports. A language that imports a library it did not pick, or one of FVM's test modules,
still builds, and depends on more of FVM than it says. The layer gate, the
script that checks FVM's own imports ({ref "maintaining-layers-and-imports"}[Layers and imports],
{ref "maintaining-libraries-and-imports"}[Libraries and imports]), checks a language's imports too,
by these rules:

- the language's modules import only FVM's core, at any layer, the libraries that the language
  picks, the language's own modules and the packages other than FVM that it names; never a test
  module, nor FVM's test driver;
- its tests may also import its own tests, but none of FVM's: FVM's tests, the core's and the
  libraries', are not part of its interface, and any version may change or move them, so a
  language's tests copy the toy instance they need, or use what a library provides;
- neither imports a library's validation, which holds the library's experiments and their recorded
  results: only FVM's test driver imports one from outside it, so that no test depends on an
  experiment;
- a language imports no other language, since code that two languages share belongs in FVM
  ({ref "building-a-language-changing-fvm-for-a-language"}[Changing FVM for a language]), and
  nothing in FVM imports a language.

The language states its modules and what they may import in its _row_, a TOML file of its
package, such as `layers.toml`:

```
roots = ["Toy"]
tests = ["ToyTests"]
external = ["Init", "Std"]
libs = ["FVM.Libraries.Concurrency.Pool", "FVM.Libraries.Concurrency.PoolLogic"]
```

`roots` lists the root modules of the language, `tests` those of its tests, `external` the packages
other than FVM that it imports, and `libs` the root modules of the libraries it picks. A module
under a root of the tests is a test, so the tests may also sit inside a root, as `Toy.Tests` would
inside `Toy`.

From its package's folder, the language runs the gate that comes with the version of FVM it
requires, in the copy of FVM that Lake checked out:

```
python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language layers.toml
```

The gate scans the language's package, the folder of the row's file unless `--root` names
another, and skips its top-level folders `docs/` and `scripts/`, its Lake configuration and hidden
folders such as `.lake/`, so it never reads FVM's own modules, nor the packages beside the
language's in FVM's repository. It knows FVM's modules by their names, by the rules of the version
that the language requires, so a language that moves to a newer FVM is checked against that
version. Every module it scans must be under a root of the row, its tests' included, so a new tree
of modules gets its root there, and so does the language's test driver.

The gate prints each problem of the row, such as an unknown key or a library that is not FVM's,
each import that breaks a rule, with its file and line, and each module outside the row, and fails
if it prints any. It does not check the language's Lake configuration, nor that its test driver
imports every test: they are the language's own.

The gate knows only the language of its row. An import of another language's module is, to it, an
import of a package that the row does not name, so it fails unless `external` names that package,
which a reviewer of the row sees.

# Checking a language's axioms and citations
%%%
tag := "building-a-language-checking-a-languages-axioms-and-citations"
%%%

The row that the layer gate reads
({ref "building-a-language-checking-what-a-language-imports"}[Checking what a language imports])
also gates the language's axioms. From the package's folder,
`sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .` builds every module of the row and checks
each constant as FVM's own axiom gate does, with the kernel again and the standard axioms only,
but for the certificates of `bv_decide` below; an executable's root module outside the libraries is
checked on its own, and stays a few lines that call a library function. It first reads the row's
Lean files for `native_decide` and `debug.skipKernelTC`, which an `example` would hide. Two more
keys of the row serve only this gate: `bv_decide`, the roots of the libraries of user proofs allowed
`bv_decide`, and `bv_decide_certificates`, the reviewed list of their certificates, each an axiom
that the gate admits only after running its check again over the toolchain alone.

A language's comments cite FVM's manual with the package's name before the citation,
`(fvm docs: machine layer, "FVM.Core.Machine.Frame")`, and the language's own manual without it
({ref "maintaining-docstrings-and-citations"}[Docstrings and citations]). The citation gate checks
both, from the language's folder, with
`python3 -I .lake/packages/fvm/fvm/scripts/citations.py --root .`. It reads FVM's manual from the
copy that the language builds against, so a citation is checked against the release the language
requires, and it fails, rather than passes, when that copy is missing.

# A toy language, step by step
%%%
tag := "building-a-language-a-toy-language-step-by-step"
%%%

*The toy language, the running example of this section.* The pool's tests, in the module
`FVM.Tests.Concurrency.Pool.Machine`, build a toy language on FVM from its frame semantics. Its
functions are _countdowns_, `count n`, which emit `n`, then return `0` if `n` is `0` and otherwise
call `count (n - 1)` and return `n` plus its result, and _sequences_, `seq cs`, which call each of
`cs` in turn and return the sum of their results. With threads, two more calls ask the pool to start
a thread and to wait for one. The section follows the toy from its package to a checked run,
first alone, then with threads.

```lean -show
namespace BuildingALanguage
```

*The package.* Were the toy a language of its own, its package would hold the `lakefile.toml` of
{ref "building-a-language-a-languages-repository"}[A language's package], a library for its
modules, FVM's `lean-toolchain`, and the `lake-manifest.json` that Lake writes at the first build:

```
name = "toy"
defaultTargets = ["Toy"]

[[require]]
name = "fvm"
git = "https://github.com/mistral/LLVeriM.git"
rev = "fvm-v0.6.0"
subDir = "fvm"

[[lean_lib]]
name = "Toy"
```

Its module, `Toy.lean`, imports from FVM what it uses: `import FVM.Libraries.Concurrency.Pool`
brings the pool and what the pool imports from the core, the machine layer among them, and
`import FVM.Core.Effects` brings the effects layer whole, with its judgement of termination. The
code of this section follows those two lines and opens FVM's namespaces:

```lean
open FVM FVM.Memory FVM.Concurrency
```

*What it supplies.* A frame semantics ({name}`FVM.FrameSem`) has three parameters besides its monad:
the calls `C`, the frames `Fr` and the results `R`. A call names a function and its arguments; a
frame is the state of one running function. The toy's calls are its two functions and its two
requests; a countdown's frame is at point `0` before it emits, at `1` before it calls, and at `2`
once the callee has returned, and a sequence's frame holds the calls left and the sum so far;
results are numbers:

```lean
inductive Call where
  | count (n : Nat)
  | seq (cs : List Call)
  | spawn (n : Nat)
  | join (k : Nat)

/-- A countdown at `n`, at program point `pc`, with the callee's result `acc`; or the calls left
of a sequence, with the sum so far. -/
inductive Fr where
  | count (n pc acc : Nat)
  | seq (cs : List Call) (acc : Nat)
```

The monad is the effects layer's semantic monad {name}`FVM.SemM`, whose parameters are the errors,
the language state and the events: here strings, no state (`Unit`) and numbers. The pool runs a
frame semantics as threads only over this monad, so a language that will have threads writes its
frame semantics over it from the start.

The frame semantics has three functions. {name FVM.FrameSem.init}`init` sets up the callee's frame.
{name FVM.FrameSem.fstep}`fstep` runs a frame to its next decision, a value of
`Fr ⊕ (R ⊕ (C × Fr))`: go on with `.inl`, return with `.inr (.inl r)`, or call with
`.inr (.inr (c, susp))`, leaving the suspended frame `susp`. {name FVM.FrameSem.resume}`resume`
hands a callee's result to the suspended frame, which goes on (`.inl`) or returns at once (`.inr`).
A request reaches {name FVM.FrameSem.init}`init` only when nothing intercepts it, that is, when no
step of the language's own runs in place of the call. The toy treats that as an error, since with
threads every request is intercepted first
({ref "pool-layer-a-frame-semantics-as-a-pool-program"}[A frame semantics as a pool program]):

```lean
abbrev TM := SemM String Unit Nat

def F : FrameSem TM Call Fr Nat where
  init
    | .count n => pure (.count n 0 0)
    | .seq cs => pure (.seq cs 0)
    | _ => throw "a request the pool does not implement"
  fstep
    | .count n 0 acc => do SemM.emit n; pure (.inl (.count n 1 acc))
    | .count n 1 acc =>
      pure (if n = 0 then .inr (.inl 0) else .inr (.inr (.count (n - 1), .count n 2 acc)))
    | .count n _ acc => pure (.inr (.inl (acc + n)))
    | .seq [] acc => pure (.inr (.inl acc))
    | .seq (c :: cs) acc => pure (.inr (.inr (c, .seq cs acc)))
  resume
    | .count n _ _, r => pure (.inl (.count n 2 r))
    | .seq cs acc, r => pure (.inl (.seq cs (acc + r)))
```

No function of `F` calls another or loops: a call is a value that {name FVM.FrameSem.fstep}`fstep`
returns, and FVM makes the recursion
({ref "machine-layer-three-rules-for-a-frame-semantics"}[Three rules for a frame semantics], rule
2).

*What it gets.* With `F` alone, the machine layer gives the toy its big step, {name}`FVM.callBig`,
and its machine with an explicit stack, {name}`FVM.runM`, and Lean runs both. A run of the semantic
monad reads an oracle, which answers a program's choices ({ref "effects-layer-choices"}[Choices]);
the toy makes none, so the oracle that answers zero does. The run ends, in the trace base, as
`.ret l (.ok r, s)` with its events `l`, its result `r` and its state `s`, or with an error, or
never; `obs` reads the first case. From the state `()`, `seq [count 2, count 1]` emits `2, 1, 0` and
then `1, 0`, and returns `3 + 1`, by both:

```lean
/-- A run's events and result, if it ends without an error. -/
def obs (x : TM Nat) : Option (List Nat × Nat) :=
  match x.run Orc.zero () with
  | .ret l (.ok r, _) => some (l, r)
  | _ => none

#guard obs (callBig F (.seq [.count 2, .count 1])) == some ([2, 1, 0, 1, 0], 4)
#guard obs (runM F (.call (.seq [.count 2, .count 1]) [])) == some ([2, 1, 0, 1, 0], 4)
```

The two agree on every call, not only on this one, by a theorem that the machine layer proves once
for every frame semantics, {name}`FVM.runM_call_nil`:

```lean
example (c : Call) : runM F (.call c []) = callBig F c := runM_call_nil F c
```

The toy proved nothing: a theorem that asks only for a frame semantics over a monad with the type
classes of the base, iteration and logic layers, as this one does, holds of `F` as it stands, since
{name}`FVM.SemM` has them. Others
ask for more, such as an invariant that the language proves of its own functions, and the higher
layers ask for the parameters in the table of
{ref "building-a-language-what-a-language-supplies"}[What a language supplies].

*Termination.* A program terminates when, at every oracle, its run ends with no outcome that the
language counts as an error. That claim is FVM's judgement {name}`FVM.Terminates`, which a language
proves from a total-correctness triple of the call
({ref "effects-layer-proving-termination"}[Proving termination]). A language whose programs first
run an initialisation, such as their constructors, can state it with {name}`FVM.TerminatesAfter`:
the initialisation, then the machine from the call it returns. The toy reads no oracle, so a
program's run is the same at every one, and one run proves the claim. Here every outcome counts as
an error, and whatever the oracle, the run of `seq [count 2, count 1]` halts within 40 steps, with
the result `4`:

```lean
example : Terminates F (fun _ => True) (.call (.seq [.count 2, .count 1]) [], ()) :=
  fun _ => ⟨_, (.ok 4, ()), TStep.halts_of_haltsWithin (n := 40) rfl, id⟩
```

*Threads.* The toy picks the pool, `Concurrency.Pool`. Each of its threads runs the frame
semantics on the machine, one machine step per pool step, so that threads interleave between machine
steps ({ref "pool-layer-a-frame-semantics-as-a-pool-program"}[A frame semantics as a pool program]).
A machine step never asks the pool for anything. So the toy _intercepts_ the machine states that
call a request, and gives its own step there, which may end in a _pool request_: start a thread, or
wait for one.

A call of `spawn n` starts a thread that runs `count n`, and returns the new thread's id coded as a
number; a call of `join k` waits for the thread whose id's code is `k`, and returns that thread's
result. `req` reads a machine state about to call either, with the suspended frames `st` under it,
as a request.

The function `call` answers a request with a {name}`FVM.Concurrency.Next`, which says how the
thread's step ends; its parameters are the language state, the memory, a thread's control, where
its next step starts ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
configurations]), and a thread's result. `.spawn` starts the child at a call of `count n`, in the
parent's state, and resumes the parent at `.ret i.enc st`, which returns the code of the child's id
`i` into the suspended frames. `.block` with `.join` waits until the thread of id `Tid.dec k`, the
id that `k` codes, finishes, and resumes the parent with its result:

```lean
def req : MState Call Fr Nat → Option (Call × List Fr)
  | .call (.spawn n) st => some (.spawn n, st)
  | .call (.join k) st => some (.join k, st)
  | _ => none

def call (_ : Tid) : Call × List Fr → TM (Next Unit Unit (MState Call Fr Nat) Nat)
  | (.spawn n, st) => do
    let s ← get
    pure (.spawn (.call (.count n) []) s fun i => .ret i.enc st)
  | (.join k, st) => pure (.block (.join (Tid.dec k) fun r => .ret r st))
  | _ => throw "not a request"
```

A spawn also takes a kind, left here at its default, {name FVM.Concurrency.DropKind.sync}`sync`: it
orders the parent's earlier events before the child's. A spawn that starts work running beside its
issuer, such as a memory copy carried out in the background, takes the kind
{name FVM.Concurrency.DropKind.unsync}`unsync`, which orders nothing
({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]). A step that gives up the
right to join a thread blocks on `.detach` as one that joins blocks on `.join`. A detach reads and
changes the detached thread's entry, its record in the pool, while a step reads only its own
thread's entry and the shared memory; so the pool answers it at the detaching thread's next move,
as it answers a join, and not the step that asks for it ({ref "pool-layer-waits"}[Waits]).

{name}`FVM.Concurrency.ThreadSem.ofFrame` makes the frame semantics, the interception and the step
at a request a _thread semantics_, the pool's way to run a frame semantics as threads, whose
controls are here the machine states. A language that keeps more in a thread's control, such as a
call of a synchronisation object in progress between two of its steps
({ref "sync-objects-a-blocking-call-between-its-steps"}[A blocking call between its steps]), may
write a {name}`FVM.Concurrency.ThreadSem` with controls of its own beside the machine states.

The toy's thread semantics gives the pool program, a {name}`FVM.Concurrency.Prog`, at the identity
lens: the toy has no memory to share, so its whole state, `()`, is the memory. The program's
parameters are the language state, the memory, the errors, the events, a thread's control (here a
machine state), a thread's result, and the memory's events (none here, `Unit`):

```lean
def prog : Prog Unit Unit String Nat (MState Call Fr Nat) Nat Unit :=
  (ThreadSem.ofFrame F req call).prog (Lens.self Unit)
```

The pool runs `prog` from one thread, the main thread, at the schedule that its oracle gives. The
oracle `po` gives every thread the zero oracle and answers the scheduler `0`, which picks the first
thread that can move. {name FVM.Concurrency.Cfg.init}`Cfg.init () () main` starts with the memory,
the first `()`, and the main thread in the language state, the second `()`, at the control `main`.
The main thread spawns `count 2`, counts down from `1` itself, then joins its child, the first child
of the main thread. A run that ends without a fault gives its log `l` and its last pool
configuration `k`, whose `thr` lists the threads in creation order;
{name FVM.Concurrency.ownProj}`ownProj t` reads thread `t`'s own events out of the log, and a
thread's status says how it ended:

```lean
def po : POrc := { thr := fun _ => Orc.zero, sched := fun _ => 0 }

def child : Nat := (Tid.root.child 0).enc

def main : MState Call Fr Nat := .call (.seq [.spawn 2, .count 1, .join child]) []

/-- Each thread's own events, and how each thread ended. -/
def poolRun : Option (List Nat × List Nat × List (Option Nat)) :=
  match run prog po (Cfg.init () () main) with
  | .ret l (.ok (), k) => some (ownProj .root l, ownProj (Tid.root.child 0) l,
      k.thr.map fun th => match th.status with
        | .done r => some r
        | _ => none)
  | _ => none

#guard poolRun == some ([1, 0], [2, 1, 0], [some (child + 4), some 3])
```

The main thread emits its own countdown, `1, 0`, the child its own, `2, 1, 0`, and the main thread
returns the child's id's code, plus its countdown's sum `1`, plus the child's result `3`.

Two things are worth noticing. One frame semantics serves both runs: the toy wrote its functions
once, and threads cost it two requests. And the pool's theorems hold of `prog` as the machine
layer's hold of `F`, each under its own hypotheses.

The pool's {name}`FVM.Concurrency.ThreadSem.events_step_mach_plain` holds of the toy as it stands,
and its tests apply it there: at a machine state that the toy does not intercept, a thread's step
has the events of one machine step of `F`. It asks only that the thread semantics do nothing before
a step or around a machine step, and finish a thread when its machine returns, as that of
{name FVM.Concurrency.ThreadSem.ofFrame}`ofFrame` does. {name}`FVM.Concurrency.ThreadSem.run_call`,
that a pool of one thread runs as the big step, asks more: that the program log no memory event
({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]), which holds of `prog`, and
that no machine state be intercepted, which fails for `prog`. The pool's tests apply it to the toy
built with an interception that never fires, `ThreadSem.ofFrame F (fun _ => none) call`.

```lean -show
end BuildingALanguage
```

# Running fast
%%%
tag := "building-a-language-running-fast"
%%%

A language built on FVM needs no interpreter of its own: its definition runs. Compiled from the
definition, and run natively or by Lean's interpreter as `#eval` runs code,
{name}`FVM.Exec.runCall` runs a frame semantics at fixed oracles, for at most a given number of
steps, in the trace layer's driver. A run that finishes is the semantics' run
({ref "effects-layer-the-executable-run"}[The executable run]). Such a run is as fast as the
language's definitions, but for one cost that they do not show. Lean's values are immutable, and
compiled code updates a value in place, on the value itself, only when it holds the only reference
to it; otherwise it copies the value first. A memory kept in an array or a hash map and held twice
is copied whole at each request that writes it, so a run that writes `n` times into a memory that
grows with it takes time quadratic in `n`, where in place it takes linear time. Replays of a run
have costs of their own, and *Replays* says how a language avoids them.

*When an update copies.* A run passes its state from step to step: each state is a configuration,
the machine's state ({ref "machine-layer-the-machine"}[The machine]), with the language state, the
memory included, beside it. A step holds the only reference to that state unless something else
still refers to it. Three parts of a run can. The first is the run's observer, the function `tap`
with which the trace layer's driver folds each step into an accumulator of the language's
({ref "trace-layer-an-executable-driver"}[An executable driver]). The second is a request, an
operation on the memory that the memory model's handler answers
({ref "memory-layer-operations-and-the-handler"}[Operations and the handler]). The third is the
pool that runs threads ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
configurations]). In a run of a language, these hold a value twice, each with its remedy:

:::table +header
*
  * what holds the value twice
  * remedy
*
  * an observer that reads a state once the state's step has run
  * a summary of the state that keeps no part of it, which the language chooses (*The run loop*)
*
  * a request through a lens, whose handler runs on the memory that the state still holds
  * the request as a check, then a write in place, which FVM gives and the language installs
    (*Requests in place*, *Installing it*)
*
  * a check whose answer holds a part of the memory that the write then updates
  * the language's check answers with no part of the memory that the write updates
*
  * a write that updates the memory, then reads the memory from before the update, such as an
    allocation that extends the memory, then reads the old number of blocks as the new block's
    index
  * the language's write reads what it needs before it updates
*
  * a handler that keeps the memory from before the request, such as one that logs each request's
    accesses from the memory before the request and the memory after it
  * none: its writes copy
*
  * the pool's executable run, which keeps the pool configuration, and its memory, during a
    thread's step, and keeps the memory in the entry of the thread that stepped last
  * the pool's run in place, which FVM gives (*Threads*)
:::

*The run loop.* {name}`FVM.Exec.runCall` takes the language's observer, `tap`, and the summary `π`
that the observer reads of each state. The driver computes the summary before the state's step and
hands it to the observer after the step. A summary that keeps no part of the state, such as the
size of the memory, or a constant for an observer that counts the steps, leaves the step the only
reference to the state. The identity, which hands the observer the whole state, keeps the state
alive across the step, and the step's first write to each part of it then copies that part. The
tests of `FVM.Core.Trace.Exec` check this order in Lean's interpreter.

*Requests in place.* A program issues a request through a lens `L` onto the memory inside the
language state, with `ι` mapping the memory's errors to the language's:
{name}`FVM.Memory.memOp` runs the handler on the memory that the state still holds
({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]). Taking the memory out of
the state before the handler runs would leave the memory held once, but it would not be the same
program. A request that fails leaves the state as it was; a request that had taken the memory out
would fail with the memory missing from the state, since a run that ends with an error keeps the
state at the error ({ref "effects-layer-why-outcomes-sit-outside-the-state"}[Why outcomes sit
outside the state]). The memory can be taken out only once the request is known to succeed.

So a request that updates the memory is cut in two: a _check_, which reads the memory and may
fail, and a _write_, which cannot fail and makes the update. A request _splits_ into the two,
`Splits o check write` ({name}`FVM.Memory.Splits`), when at every memory the handler's answer to
the request `o` is the write applied to what the check returns, or the check's error. A request
that never fails splits with a check that always passes.

`memOpInPlace L ι check write` ({name}`FVM.Memory.memOpInPlace`) runs the check on the memory in
the state. On an error it leaves the state as it was, as the request does. On success it takes the
memory out of the state, puts the model's initial memory in its place, runs the write on the
memory taken out, and puts the new memory back. For a request that splits, the two forms are equal
({name}`FVM.Memory.memOp_eq_inPlace`):

```
memOp L ι o = memOpInPlace L ι check write      -- for Splits o check write
```

The function that takes the memory out, {name}`FVM.Memory.Lens.take`, is never inlined. Inlined,
its write of the initial memory into the state could be merged by the compiler with the later
write of the new memory, into one write made after the request's write; the state would then still
hold the old memory while the request updates it.

*Installing it.* A language proves its programs with {name FVM.Memory.memOp}`memOp`, whose rules
the memory layer gives, and wants them to run as {name FVM.Memory.memOpInPlace}`memOpInPlace`. A
`@[csimp]` lemma gives both. It is an equation `@f = @g` between two constants, which Lean's
compiler applies: every definition compiled after the lemma runs `g` where it calls `f`, while
proofs, `decide` and the kernel see `f`. Such a lemma takes no parameters and no hypotheses:
whatever the two functions take as arguments, it states that they are equal at every value of
them. The form in place of a request depends on its check and its write, which the arguments of
{name FVM.Memory.memOp}`memOp` do not carry and a hypothesis cannot supply, so FVM cannot state
one for {name FVM.Memory.memOp}`memOp` itself. The lemma is about a function of the language's
own, which picks each request's check and write by cases on the language's requests.

A language therefore sends every request through one function of its own, a plain `def`; writes
that function's form in place, by cases on the request; and proves the lemma from the splits, right
after the two definitions and before every definition that calls the function. Here `Op` is the
memory model's type of requests, with two, `load` and `store`; `L`, `ι`, `ε`, `σ` and `E` are the
language's own (taken as section variables instead, they become arguments of both functions, and
`funext` introduces them too); and `store_splits i v` proves
`Splits (.store i v) (storeCheck i) (storeWrite i v)`:

```
def access {β : Type} (o : Op β) : SemM ε σ E β := memOp L ι o

def accessFast : {β : Type} → Op β → SemM ε σ E β
  | _, .store i v => memOpInPlace L ι (storeCheck i) (storeWrite i v)
  | _, o => memOp L ι o

@[csimp] theorem access_eq_fast : @access = @accessFast := by
  funext β o
  cases o with
  | load i => rfl
  | store i v => exact memOp_eq_inPlace L ι (store_splits i v)
```

A load updates nothing, so it keeps its plain form: its handler answers with the memory it was
given, which the state already holds. The checks and the writes are the language's, and follow the
remedies of the table's third and fourth rows. The tests of `FVM.Core.Memory.InPlace` do all of
this for a memory whose cells are one array.

*Threaded accesses.* A threaded access ({name}`FVM.Memory.memOpT`) also reads and writes the running
thread's state beside the memory ({ref "memory-layer-the-running-threads-state"}[The running
thread's state]): its family maps each thread state to a request, whose answer carries the new
thread state. It calls {name FVM.Memory.memOp}`memOp` itself, inside FVM's own compiled code, not
the language's function, so the language's lemma, which replaces calls of that function only, does
not reach it. Its form in place,
{name}`FVM.Memory.memOpTInPlace`, takes a check and a write for each thread state: it reads the
thread's state, runs the check and the write for that state as
{name FVM.Memory.memOpInPlace}`memOpInPlace` does, and writes the new thread state back;
{name}`FVM.Memory.memOpT_eq_inPlace` equates the two forms when the request splits at every thread
state. So a language sends its threaded accesses through a function of its own too, installed by a
`@[csimp]` lemma of its own proved from that equation; the tests of
`FVM.Core.Memory.InPlace` do so for a store that counts the thread's writes.

*Threads.* The pool of `Concurrency.Pool` runs each thread's step on a language state that holds the
shared memory ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
configurations]). The pool's executable run, {name}`FVM.Concurrency.runExec`, holds the memory
more than once while a step runs, so each step copies the memory at its first write, whatever
the request's form. A language runs its pool with {name}`FVM.Concurrency.runExecIn` instead,
which holds the memory once. It is proved equal to the pool's executable run up to the threads'
entries, which it keeps _hollow_: their language states' memory component replaced by a
placeholder memory
({ref "pool-layer-running-in-place"}[Running in place] says why). The language gives the
placeholder, such as its empty memory, and the way its program's memory events read the memory
before a step: a summary `π` of that memory, taken before the step and keeping no part of it, and
a function `after` of the summary and the memory after the step, with
`p.ext m m' = after (π m) m'` for the program's hook `ext`; a program with no memory events takes a
constant summary, and one whose memory events need the whole memory before a step takes the
memory itself, `π := id` and `after := p.ext`, so that no program needs the executable run, though
its steps then copy the memory as the executable run's do. A memory whose own handler keeps the
memory from before a request, to log the request's accesses, still copies at that request whatever
the summary (the table's fifth row).

The run in place ends as the executable run does, with the same events and outcome, and a finished
one is reachable. Its entries hold the placeholder in their memory components, so a language reads
a thread's state at a run's end through {name FVM.Concurrency.Cfg.stateOf}`Cfg.stateOf`, which is
the same in both runs ({name}`FVM.Concurrency.Cfg.stateOf_hollow`). The run in place serves every
observation of an end that filling the entries with those states leaves unchanged
({name}`FVM.Concurrency.runExecIn_serves`), but not an entry's language state as the entry holds
it: a finished thread's entry holds the memory the thread finished at through the executable run,
and the placeholder through the run in place ({ref "pool-layer-running-in-place"}[Running in
place] says what the run serves).

*Replays.* Compiled code reads a replay's answers through arrays, the pool's recorded scheduler
included, so that a replay of one thread's oracle, or of a pool's scheduler, takes time linear in
its number of answers ({ref "effects-layer-replaying-a-run"}[Replaying a run] says why and how). A
pool replay at {name}`FVM.Concurrency.POrc.ofList` has a second cost, each thread's oracle built
again at each of its steps. A language replays a pool run by calling
{name}`FVM.Concurrency.POrc.replay`, or {name}`FVM.Concurrency.POrc.ofListOnce` given the threads'
ids, which build each recorded thread's oracle once, and states its replay theorems at it
({name}`FVM.Concurrency.Reach.at_replay`); the same pool oracle written out as
{name FVM.Concurrency.POrc.ofList}`POrc.ofList` of the recorded answers keeps the cost
({ref "pool-layer-replaying-a-run"}[Replaying a run] says why and how).

*Measuring.* No theorem says when compiled code updates in place, since compiled code is not part
of the logic, so a language checks that its updates do, as FVM's tests do for the run loop, for
a request and a threaded access in place, and for the pool's run in place and its letter-first run
in place. In Lean's interpreter,
as `#eval` runs code, a test reads the address of the memory's array, by Lean's
{name}`ptrAddrUnsafe`, before and after each request: an update in place leaves the array where it
was, and a copy moves it. An array that grows gets its room reserved
first, since a push past its room moves it even in place. An address is not a value of the logic,
so the test reads it in `unsafe` code, which no definition of the language and no theorem uses;
`#eval` runs it. The run creates its own state inside the code that `#eval` runs: in the tests, a
state that came from outside the run was held a second time at the first request, which then
copied.

Natively compiled code, and a memory that is not one array, can also be checked by time, on runs
whose memory grows with their writes: a run whose time grows linearly with its number of writes
updates in place, and one whose time grows quadratically copies somewhere. Measured so, natively,
by a program that the repository does not keep, the workers of the pool's tests of the run in
place (`FVM.Tests.Concurrency.Pool.Run.InPlace`),
four threads storing into an array memory with as many cells as they make stores, take time linear
in the number of stores through the run in place, and quadratic through the executable run. They
do so under a scheduler that interleaves them pseudo-randomly, and under one that runs each thread
to its end before the next, so that the copies do not come from switching threads.

*What the language decides.* Beyond its splits, a language chooses:

- the representation of its memory: an array, a hash map, or a tree map, whose update when shared
  copies one path of the tree rather than the whole;
- the cost of its own definitions, such as a scan of every block at each allocation, which no
  sharing explains;
- whether a handler keeps the memory from before a request (the table's fifth row);
- the summary of its memory that the pool's run in place takes before a step, and the observer of
  its letter-first run in place: one that keeps the memory, such as `π := id` or an observer that
  returns the memory, makes every step copy it ({ref "pool-layer-running-in-place"}[Running in
  place]).

# Changing FVM for a language
%%%
tag := "building-a-language-changing-fvm-for-a-language"
%%%

A language sometimes needs what FVM lacks: a type class with one more field, a lemma about one of
FVM's types, a pool request it cannot express, a library. The change goes into FVM, through a pull
request that FVM's maintainers review in their own repository (the public repository, a copy of it
at each release, takes such a request as an issue), and the language uses it from a later version.
FVM is shared, so a change made once reaches every language; and FVM never imports a language, so it
holds no language's own code.

*What goes where.* A change belongs in FVM when another language could use it and it can be said
without the language's name: a parameter of a type class or a structure, a definition or a theorem
about FVM's types, a module, a library. It stays in the language's package when only that
language needs it: the language's syntax and front end, its instances of FVM's type classes and its
values of FVM's structures, such as its frame semantics, and its proofs about its own programs. Code
that two languages would each write the same way belongs in FVM, as a library if not every language
needs it.

*How a change is made.* The change follows `CONTRIBUTING.md` like any other. It is stated
generically, tested on a toy instance in FVM's tests, since FVM cannot import the language that
asked for it, and explained in its chapter of this manual. Its pull request says which language
needs it and why, and links the language's branch where one builds against it, or, for a generic
piece, that no language has asked for it yet, what it serves and which kind of language could use
it, so that a reviewer can judge whether its parameters are general
enough, but its code and text name no language.

*A choice's default.* Where a language's definition decides what FVM cannot, such as a classifier
of errors or a reading of synchronisation, FVM gives a default only when one reading is neutral, as
a named definition whose docstring says why it is the default. The rule covers the choices that
decide a verdict, such as the error kinds of the pool's own faults; a field that describes a type,
whose default says that a feature is absent, and a parameter that only scopes a proof are not such
choices. A choice with no neutral reading has
none, and its docstring says what either reading would get wrong. The lemmas that hold at a default
are named after it and take it as a hypothesis, so that a language that keeps the default uses
them, and one that chose otherwise sees which statements it leaves (`CONTRIBUTING.md`, "A change
for a language").

*Used before it is merged, or provisional.* FVM may merge a change that a language asks for before
the language requires it and before it is shown to use each piece, so that a release line that
several languages share is not blocked on one of them. Such a change enters as provisional
({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]): a version may
change or remove it without an alias, and its tag lists that as a break. Where a branch of the
language builds against the change's branch and uses the change where it asked for it, the pull
request links that branch. A theorem is only useful to a language that can prove its hypotheses, and
a parameter only to one that sets it; trying it on the language is how both are known, and a change
that the language never uses may be removed by a new version. A _generic piece_ serves any language
and can be said without a language's name: a library, a module, a definition or theorem about FVM's
types, or a proof tool. One that no language has asked for yet may be merged without a user, so that
languages need not each write it. Since no language has shown that it can use it, it enters as
provisional ({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]), so
that a version may still change its form once a language uses it. It is tested on toys and explained
in this manual like any other change, and the pull request that merges it adds it to the list of
provisional pieces in `CONTRIBUTING.md`.

*What it costs the other languages.* A change that adds a module, or a declaration that is neither
an instance nor a `@[simp]` lemma, keeps every other language building, unless a language declares
the same name, or uses that name unqualified where an `open` makes the new declaration visible too.
A change that renames or restates something, or adds an instance, a `simp` lemma or a field, lists,
in its pull request, what its users must change; the next version's tag collects the lists, and a
maintainer makes that version by `CONTRIBUTING.md`'s rules ("Versions and tags").

A field with a default added to a structure or a type class keeps building the code that writes the
type's values with `where` or `{ … }`, as the toy does, but not the code that builds them by
position (`⟨…⟩`, or the constructor applied to its fields) or matches them by position. So
languages write FVM's structures by their fields' names.

A language declares nothing in FVM's namespaces: its rules about its own instances live in its own
namespace, so that a name that a new version of FVM adds never meets one of the language's. It
locates its accesses, for instance, by an instance of the byte binding's
{name}`FVM.Memory.Binding.AccessPointer` for its pointer type, and writes `.of q t`
({name}`FVM.Memory.Binding.AccLoc.of`, {ref "bindings-memorybindingbyteslab"}[its labels]), rather
than declaring its own `AccLoc.of` in FVM's namespace.

*While the change is in review.* A development branch of the language may require FVM at a commit
of the change's branch in FVM's repository, by its hash, and a person who changes both together
builds the language against a local FVM through an override
({ref "building-a-language-a-languages-repository"}[A language's package]). Its main branch
requires tags only: a branch's commit may be gone once the branch is merged. Once the change is in
a version, the language moves its `rev` to that version's tag. So languages that each need a change
do not wait for one another: each proposes its own, and each moves to the first version that has
it.

# Keeping in step with FVM
%%%
tag := "building-a-language-keeping-in-step-with-fvm"
%%%

FVM moves on while each language stays on the version of FVM it requires and moves when it chooses.
Left alone, the languages would drift apart: each move would cross many changes at once, and two
languages could no longer be used together. Four rules keep the moves small and the languages
compatible; `CONTRIBUTING.md` ("Keeping languages in step") states them for FVM's maintainers.

*One FVM per build.* A build holds one copy of FVM, whatever its packages require. When a project
requires two languages that require different versions of FVM, Lake picks one without a word: the
version that the project requires itself, if it requires FVM, otherwise that of the language it
lists last. The other language then fails with errors in its own modules, or builds against a
version it was never checked with. So languages meant to be used together require the same version
of FVM, and a project that combines them requires that version itself. A language also states, in
its root module, the version it is checked against, with {name}`FVM.version`, which FVM's root
module `FVM.Core` declares:

```
example : FVM.version = "0.6.0" := rfl
```

It is the version of the FVM in the build, so under any other version this line fails, and the
error shows the version that the language expected.

*Renames that keep building.* A change to FVM that renames a declaration keeps the old name for one
version, as an alias that Lean marks deprecated,
`@[deprecated newName (since := "fvm-v<version>")]`, where `<version>` is the version that renames.
A language that moves to that version still builds, and each use of the old name warns with the
new one, so the move and the renaming are two steps rather than one. The next version removes the
alias. The tag's message lists the renames with the other changes that may break a language
({ref "building-a-language-a-languages-repository"}[A language's package]). An alias keeps a name,
not the rest of a declaration's interface: a renamed namespace, attribute, field or constructor, a
changed implicit argument or a moved entry module has no deprecated form. FVM gathers such changes
into one version rather than spreading them over several, and that version's tag says so at its
head, so that a language makes one move for all of them.

*Provisional pieces that may still change.* The aliases hold for every declaration but FVM's
_provisional_ pieces: the proof tools that are young and that no language relies on yet, such as the
ghost forms of the loop and recursion rules and the specifications that FVM registers for Lean's
`vcgen`, and every module, library or declaration that entered without a language that uses it, or
before the language that asked for it required it. A
provisional module says so in the first paragraph of its docstring, and a provisional declaration in
a stable module in the first paragraph of its own, right after its headline, or first where it
has none: "Provisional", then a colon and what it covers or why, or a full stop. A version may
change or remove a provisional piece without an alias, and its tag lists the change with the
others and repeats the additions to the list of provisional pieces. A provisional piece becomes
stable, and from then on keeps an alias when renamed, in the version whose tag says so, once a
language relies on it; `CONTRIBUTING.md` ("Versions and tags") lists both tiers and the provisional modules, libraries and declarations.

*At most one version behind.* A language requires FVM's latest minor version or the one before it.
Each move then crosses the changes of one version, while that version's deprecated aliases still
stand; a language that waited longer would meet renamed declarations whose old names are gone.

*Built on FVM's latest code, before moving.* A language sees what its next move costs by building
against FVM's latest code, with FVM taken from a checkout of FVM's repository through an override
({ref "building-a-language-a-languages-repository"}[A language's package]), and running its tests. A
failure there holds nothing back: a change to FVM may break a language's code, since the language
stays on its version until it moves, and the build shows what that move needs.
