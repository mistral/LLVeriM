# The FVM manual

The documentation of FVM is a [Verso](https://github.com/leanprover/verso) manual, the format of
the Lean reference manual. This directory is its source: a Lake package of its own, which depends on
Verso and on FVM's package, `fvm`, its parent folder, so FVM itself never depends on Verso.

To read it, build it as "Build" says, then serve the folder over HTTP as "View" says.

The manual is written for reviewers and maintainers of FVM, and for those who build a language on
it. It has two numbered parts. The core's part has the main ideas, one chapter per layer (an
explanation, then a `Reference` part with the main declarations of each module), and a chapter on
the bases, which also lists the modules of the trace base. The libraries' part has one chapter per
library, or per pair of close libraries, with a sub-part for each group of libraries. A chapter on
working on FVM, one on building a language on FVM as a package of its own, the credits for the
ideas taken from other work, and a glossary follow the parts.

| file | tag | chapter |
|---|---|---|
| `FVMManual.lean` | `fvm` | front page: what FVM is, who the manual is for, and where to start |
| `FVMManual/Core.lean` | `core` | part 1, The core: what the core is and the table of its layers; includes the core's chapters: the main ideas, and the layers' chapters with the bases' |
| `FVMManual/Libraries.lean` | `libraries` | part 2, Libraries: what goes in a library rather than the core, the table of the libraries, and the rules between them; includes each library's chapter, `FVMManual/Libraries/<Name>.lean`, or a group's sub-part, `FVMManual/Libraries/<Group>.lean`, which includes `FVMManual/Libraries/<Group>/<Name>.lean` |
| `FVMManual/Ideas.lean` | `ideas` | The main ideas: an informal tour of the whole design |
| `FVMManual/Base.lean` | `base-layer` | The base layer |
| `FVMManual/Iteration.lean` | `iteration-layer` | The iteration layer |
| `FVMManual/Logic.lean` | `logic-layer` | The program-logic layer |
| `FVMManual/Machine.lean` | `machine-layer` | The machine layer |
| `FVMManual/Machine/Reference/<Module>.lean` | `machine-layer-fvm…` | the Reference section of `FVM.Core.Machine.<Module>`, a section module of The machine layer |
| `FVMManual/Bases.lean` | `bases` | The bases: `Option`, the log base and the trace base |
| `FVMManual/Trace.lean` | `trace-layer` | The trace layer |
| `FVMManual/Effects.lean` | `effects-layer` | The effects layer |
| `FVMManual/Choice.lean` | `choice-layer` | The choice layer |
| `FVMManual/Memory.lean` | `memory-layer` | The memory layer |
| `FVMManual/Memory/Reference/<Module>.lean` | `memory-layer-fvm…` | the Reference section of `FVM.Core.Memory.<Module>`, a section module of The memory layer |
| `FVMManual/Libraries/IEEEFloat.lean` | `ieee-float` | IEEE floating point: the library `IEEEFloat` |
| `FVMManual/Libraries/FrontendKit.lean` | `frontend-kit` | The front-end toolkit: the library `FrontendKit` |
| `FVMManual/Libraries/TestKit.lean` | `test-kit` | The test kit: the library `TestKit`, a compiled runner for a package's heavy checks |
| `FVMManual/Libraries/Concurrency.lean` | `concurrency-libraries` | Concurrency libraries |
| `FVMManual/Libraries/Concurrency/Graphs.lean` | `graphs-and-models` | Graphs and models |
| `FVMManual/Libraries/Concurrency/Pool.lean` | `pool-layer` | The pool |
| `FVMManual/Libraries/Concurrency/Pool/Reference/<M>.lean` | `pool-layer-fvm…` | section modules |
| `FVMManual/Libraries/Concurrency/PoolLogic.lean` | `pool-logic` | The pool logic |
| `FVMManual/Libraries/Concurrency/PoolGraph.lean` | `pool-graph` | The graph of a pool run |
| `FVMManual/Libraries/Memory.lean` | `memory-libraries` | Memory libraries: the group `Memory`, a sub-part of the libraries' part, and how its members relate |
| `FVMManual/Libraries/Memory/WeakModels.lean` | `graph-models` | Weak memory models: the library `Memory.WeakModels` |
| `FVMManual/Libraries/Memory/Races.lean` | `races` | Races along a run: the library `Memory.Races` |
| `FVMManual/Libraries/Memory/Binding.lean` | `bindings` | Bindings: the library `Memory.Binding` |
| `FVMManual/Libraries/Memory/Binding/<Part>.lean` | `bindings-…` | sections of Bindings' explanation, in files of their own that the chapter includes |
| `FVMManual/Libraries/Memory/Binding/Reference/<M>.lean` | `bindings-memorybinding…` | section modules of Bindings' longest modules |
| `FVMManual/Libraries/Memory/Product.lean` | `memory-products` | Memory products: the library `Memory.Product` |
| `FVMManual/Libraries/SyncObjects.lean` | `sync-objects` | Synchronisation objects: the library `SyncObjects` |
| `FVMManual/Libraries/GpuKit.lean` | `gpu-kit` | GPU kernel launches: the library `GpuKit` |
| `FVMManual/Libraries/OS.lean` | `os` | Operating system: the library `OS` |
| `FVMManual/Libraries/OS/KernelReadings.lean` | `os-kernel-readings` | the Kernel readings section, a section module of the OS chapter |
| `FVMManual/Libraries/OS/Table.lean` | `os-the-kernels-table` | the kernel's table section, a section module of the OS chapter |
| `FVMManual/Maintaining.lean` | `maintaining` | Working on FVM: checks, layout, tests and validation, code names, citations, pitfalls |
| `FVMManual/BuildingALanguage.lean` | `building-a-language` | Building a language on FVM: a language's package, what it supplies, where its parts go, the libraries it picks, a toy language, changes to FVM, keeping in step with FVM |
| `FVMManual/Credits.lean` | `credits` | Credits: the sources of the ideas taken from other work, references |
| `FVMManual/Glossary.lean` | `glossary` | Glossary |
| `Main.lean` | | the executable `fvm-manual`, which renders the HTML: a page per part, group of libraries (listed in `groupTags`) and chapter |

Building the manual elaborates every Lean block of every chapter against FVM, in order within the
chapter, and renders the docstring of each declaration that a `Reference` part lists. A broken
example or a renamed declaration fails the build.

## Section modules

Lean elaborates a module on one core, and most of a long chapter's build goes to the docstrings of
its Reference, which Verso renders one by one. So the longest chapters, The memory layer, The pool
and The machine layer, keep each module's Reference section in a _section module_ of its own, and
Bindings those of its longest modules, `<Chapter>/Reference/<Module>.lean` beside the chapter's
file `<Chapter>.lean`, and these build in parallel: the section of `FVM.Core.Memory.Model` is
`FVMManual/Memory/Reference/Model.lean`. The chapter imports its section modules and includes
each at its place in the Reference, with `{include 2 FVMManual.Memory.Reference.Model}`. The
Reference's opening and its last section, on using the layer or the library, stay in the chapter's
file. Bindings also keeps three sections of its explanation in files of their own,
`Binding/<Part>.lean`, included the same way.

A section module starts as its chapter does, with the same imports, `open`s and options. Its title
is the section's heading (``#doc (Manual) "`FVM.Core.Memory.Model`" =>``), followed by the section's
`%%%` block, and its subsections are two levels higher than in the chapter (`#` for the chapter's
`###`). The rendered manual is the same as with the section in the chapter's file: the same
headings, tags, order and numbering. A new module of these layers or of the pool gets a section
module, with its `import` and its `{include 2 …}` in the chapter.

## Build

From this directory, with the toolchain of `lean-toolchain` (the same as FVM's, in the parent
folder):

```sh
lake build           # the first time: fetches Verso, then builds Verso, FVM and the manual
lake exe fvm-manual  # writes the HTML to _out/html-multi/
```

The first build compiles Verso and the core and every library of FVM, which the chapters import.
After that, editing a chapter rebuilds that chapter only, and editing a section module rebuilds it
and its chapter.

## View

Links between pages do not work from `file://` URLs. Serve the output instead:

```sh
python3 -m http.server 8000 -d _out/html-multi
```

and open <http://localhost:8000/>.

## Editing

How to write a chapter's explanation, and how to check it, is in the repository's writing guide,
`../../WRITING.md`, which every package's manual follows, and in `WRITING.md`, which adds the
rules of FVM's manual alone.

Chapters are written in Verso's markup, which is close to Markdown: `*bold*`, `_emphasis_`,
`{ref "tag"}[text]` for a link to a section with that `tag`, `{docstring FVM.name}` for a
declaration's docstring, and ```` ```lean ```` blocks, which are elaborated. Name a declaration in
the text as ``{name}`FVM.name` ``, not as plain code: the build fails if the declaration does not
exist, and the page links it to its docstring. Module names (`FVM.Core.Machine.Frame`), expressions,
and the declarations of the tests, which the manual does not import, stay plain code. A chapter's
tag is in the table above. A section's tag is the chapter's tag, a hyphen, and the heading in lower
case with spaces as hyphens and punctuation removed: `maintaining-checking-a-contribution`. A
section keeps its tag when its heading is renamed or it moves, so that links to it keep working. So
a tag may differ from its heading: a renamed section keeps the tag of its first heading
(`effects-layer-why-the-oracle-is-a-reader` for "Why the oracles are in a reader"), a section that
moved keeps the tag of its former chapter (`background-fixpoint-induction`, in The base layer), and
a Reference section keeps the tag of its module's former path, in its former chapter
(`pool-layer-fvmconcurrencybarrierdropkind`, in Graphs and models), and keeps the tag of its
module's name from before the prefixes `FVM.Core`, `FVM.Libraries`, `FVM.Tests` and
`FVM.Validations` (`machine-layer-fvmmachinebounded` for `FVM.Core.Machine.Bounded`). Read a
section's tag in its `%%%` block before linking to it.

## Citations in the Lean sources

Comments in the core, the libraries, their tests and validation, `scripts/` and `CONTRIBUTING.md`
cite the manual as `(docs: <chapter>, "<section heading>")`, such as `(docs: machine layer,
"FVM.Core.Machine.Frame")` or `(docs: working on FVM, "Checking a contribution")`. The chapter is a
citation name from the table below, and the section heading is quoted verbatim from that chapter,
without its backquotes. A citation may list several targets separated by `;`, and a target may end
with a rule number: `(docs: machine layer, "Three rules for a frame semantics", rule 2)`.

The citation names are what `scripts/citations.py` reads: it checks each citation against this
table and the headings of the chapter's file and of its section modules. A chapter's citation name
is its title without a leading "The", in lower case except for names such as FVM, IEEE and GPU:
`program-logic layer` for The program-logic layer, `working on FVM` for Working on FVM. A new
chapter gets a row here, and a chapter whose title changes gets the new name here and in every
citation of it.

| citation name | file |
|---|---|
| `FVM documentation` | `FVMManual.lean` |
| `core` | `FVMManual/Core.lean` |
| `libraries` | `FVMManual/Libraries.lean` |
| `main ideas` | `FVMManual/Ideas.lean` |
| `base layer` | `FVMManual/Base.lean` |
| `iteration layer` | `FVMManual/Iteration.lean` |
| `program-logic layer` | `FVMManual/Logic.lean` |
| `machine layer` | `FVMManual/Machine.lean` |
| `bases` | `FVMManual/Bases.lean` |
| `trace layer` | `FVMManual/Trace.lean` |
| `effects layer` | `FVMManual/Effects.lean` |
| `choice layer` | `FVMManual/Choice.lean` |
| `memory layer` | `FVMManual/Memory.lean` |
| `IEEE floating point` | `FVMManual/Libraries/IEEEFloat.lean` |
| `front-end toolkit` | `FVMManual/Libraries/FrontendKit.lean` |
| `test kit` | `FVMManual/Libraries/TestKit.lean` |
| `concurrency libraries` | `FVMManual/Libraries/Concurrency.lean` |
| `graphs and models` | `FVMManual/Libraries/Concurrency/Graphs.lean` |
| `pool` | `FVMManual/Libraries/Concurrency/Pool.lean` |
| `pool logic` | `FVMManual/Libraries/Concurrency/PoolLogic.lean` |
| `graph of a pool run` | `FVMManual/Libraries/Concurrency/PoolGraph.lean` |
| `memory libraries` | `FVMManual/Libraries/Memory.lean` |
| `weak memory models` | `FVMManual/Libraries/Memory/WeakModels.lean` |
| `races along a run` | `FVMManual/Libraries/Memory/Races.lean` |
| `bindings` | `FVMManual/Libraries/Memory/Binding.lean` |
| `memory products` | `FVMManual/Libraries/Memory/Product.lean` |
| `synchronisation objects` | `FVMManual/Libraries/SyncObjects.lean` |
| `GPU kernel launches` | `FVMManual/Libraries/GpuKit.lean` |
| `operating system` | `FVMManual/Libraries/OS.lean` |
| `working on FVM` | `FVMManual/Maintaining.lean` |
| `building a language on FVM` | `FVMManual/BuildingALanguage.lean` |
| `credits` | `FVMManual/Credits.lean` |
| `glossary` | `FVMManual/Glossary.lean` |
