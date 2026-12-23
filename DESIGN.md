# The design every package follows

This file holds the design that every package of the repository follows; `AGENTS.md` holds where
each package lives and the rules that every change follows. Read it before a design change, before
placing a new piece or a package, and before reviewing either.

A package's `CONTRIBUTING.md` gives its form of this design, its sources in order and its pins,
never relaxing it; vellvm-equiv has no `CONTRIBUTING.md`. A *claim* is a theorem about one program,
or a main theorem that a module's overview presents; a *claim form*, what claims instantiate
(llvm2lean's `LlvmSafe`); a *known limit*, a place not yet as these rules ask, listed where the
package's `AGENTS.md` says (FVM's: `CONTRIBUTING.md`).

## What a design must give

**A package exists to give claims that hold of the program that runs, and that say what they mean,**
under three constraints never traded: *sound*, what is proved of the semantics holds of that
program, named assumptions aside; *exact or named*, the specification's meaning under its model of
execution, or a sound departure listed as a known limit or named as a deviation; *honest*, a claim
states all it rests on. Four preferences follow, each breaking only the ties left by those before:
one way per job and one copy of each fact, where every user can reach it; claims that apply, with
the fewest premises left open; checks on what runs over review alone; cost last, which orders the
work and never picks a weaker end state. A tie left is the maintainers'. **A premise held in a
table, a list or the trusted base is still a premise,** so a second table of trusted behaviour saves
none and is a second way to do one job. Review checks each option against it, the recommended first.

## The hierarchy of concepts

**The packages form one hierarchy of concepts, from the most abstract to the most concrete,** each
level building only on those below it, as FVM's layer gate checks (`fvm/scripts/layers.py`):

1. FVM's core, what every semantics uses, in layers, lowest first: base, iteration, program logic,
   machine, trace, effects, choice and memory;
2. FVM's libraries, beside the core, what a semantics may do without;
3. a language, over FVM: what its programs mean, and a kit for the proofs about them;
4. an application, over one or more languages, such as `applications/svcomp` and
   `applications/vellvm-equiv`, each over llvm2lean.

- **A concept is its interface and its laws, never one of its instances:** a type class, a structure
  or a function, its laws apart from its data. A level uses the concepts below it only through
  their interfaces, so that its theorems hold for every instance, a language's among them (FVM's
  manual, "What a language supplies"), and each asks only for the laws its proof uses. The one
  exception is a layer built for one instance, as the trace layer is for the trace base `T`, the
  monad whose runs keep their events.
- **What a semantics may do without is a library beside the core, never imported by it,** so that a
  language takes à la carte the libraries it needs (a sequential language takes no Concurrency
  library) and the core's theorems hold whichever it takes; a library imports only the core's
  layers and the earlier libraries whose concepts it uses (its row of `LIBS` in `layers.py`).
- **A piece sits at the lowest level that has every concept it names,** in a library if it is a new
  concept that a semantics may do without, so that every semantics with those concepts can use it
  and a fix reaches them all; no level names a higher one's concepts. So a piece of a language, a
  type class included, that names no notion of that language goes down into FVM ("Where code goes",
  "Instances go up").

**What goes where,** in the main cases (the full map: `fvm/CONTRIBUTING.md`, "Layout"; the library
each feature calls for: FVM's manual, "Which libraries a language picks"):

- *Memory:* the core's memory layer holds what a memory is (`MemModel` and its laws, the lens that
  places it in a language's state, a separation logic over any model); the Memory libraries, what
  only some languages need (`Memory.WeakModels`, `Memory.Races`, `Memory.Binding`,
  `Memory.Product`); a language, its own memory, as its instance of `MemModel`.
- *Threads:* the Concurrency libraries (the pool of threads and its logic, execution graphs, their
  models, the graph of a pool run) and `SyncObjects` (locks and other synchronisation objects).
- *The platform:* `OS`, the operating system under every process; `GpuKit`, the language-free half
  of a GPU kernel's launch.
- *Arithmetic and tools:* `IEEEFloat` for floating point, `FrontendKit` for a front end, `TestKit`
  for a compiled test runner.
- *A language:* its syntax, front end and values, its instances and values of FVM's interfaces (its
  memory model, its frame semantics), its kit, and proofs about its programs as tests and examples
  (their folders: FVM's manual, "Where a language's parts go").

## How code is shaped

These rules, like those of the hierarchy above, bind the code a change adds or rewrites; each
package lists its departures on `main` by class among its known limits. FVM's form of both, with
Lean's pitfalls, is in `fvm/CONTRIBUTING.md`.

- **A class for what a type fixes, a structure for what varies per program, a function for what has
  no laws,** data and laws apart, so that a theorem asks only for the laws it uses; a class's
  docstring says why it is no structure, of which two values could serve one type.
- **Instances go up** to their type's or class's module, and a class naming no notion of its
  language down to FVM, so that elaboration never depends on imports; a `local` or `scoped` one says
  why, in its docstring or its class's. **Generic names say what a thing is,** not its source.
- **Names stay apart by namespace, not by module:** Lean puts the declarations of every imported
  module in one table of names, so a name that a required package adds would break a requirer's
  build, or change what a short name in its code refers to, in a change that the required package
  counts as keeping its requirers building (`fvm/CONTRIBUTING.md`, "A change breaks requirers");
  hence a package declares nothing in the namespaces of those it requires (`AGENTS.md`, "The rules
  every change follows").
- **A fact is stated once, on the most generic layer where it holds,** with bridges above and a
  restated form only where a tactic needs one; its author first searches FVM, the kit and the staged
  libraries for the lemma, definition or class, and review asks what is specific in it.
- **Plausible or planned reuse makes a piece generic, and a shape that fits none of the known
  candidates waits,** a library being easier to review; the pull request names the candidates.
- **A generalisation replaces its copies in the same change, or lists those it leaves,** since the
  next author copies a copy; another package deletes its copy on moving to the release with it.
- **A generic form too narrow for an instance is widened where it lives, never forked,** since a
  fork reaches no other language: the language proposes it (`fvm/CONTRIBUTING.md`, "One FVM branch
  per language") and meanwhile stages it or keeps an interface beside FVM's whose docstring says
  what FVM's lacks.
- **Every interface has a toy instance that meets its premises non-trivially** (a lens other than
  the identity), since a toy that meets them trivially tests nothing; one toy per interface sits in
  a support module of its package's tests, which they import, never copy (a language copies FVM's:
  `fvm/CONTRIBUTING.md`, "FVM's tests are not API").
- **A language's kit follows these rules:** generic over the programs it serves, and never copied.
- **A language writes its programs' meaning once, as its frame semantics,** and derives every other
  view (the event step, the interpreter), so that what is validated is what is proved.
- **The rules yield only to a measured cost, stated in the docstring** (hot paths, kernel reduction,
  tactics, elaboration limits), the specialised form derived from the generic one or proved equal.

## Where code goes

- **Every language follows one package structure:** its semantics in layers over FVM under
  `<Lang>/`, a kit for the proofs about its programs, staged libraries for the exception below, and
  at the top the proofs about programs, which neither the semantics nor the kit imports
  (`llvm2lean/CONTRIBUTING.md`, "Top libraries sit in the top layer").
- **What every language can use is FVM's,** so that a fix reaches every user: generic proofs and
  machinery, the platform's behaviour under every program (Linux's system calls, in the library
  `OS`), and a model of a standard that no one language of the repository defines (`RC11`); a
  piece that a language asks for may enter as provisional before the language requires it
  (`fvm/CONTRIBUTING.md`, "Used before it is merged, or provisional").
- **The one exception is an interface that would fix one language's choices in FVM,** which the
  language stages as a side library in FVM's terms, importing only FVM, with a review point, until a
  second language uses it (`llvm2lean/CONTRIBUTING.md`, "Side libraries sit beside the layers").
- **A language carries no library's or program's model:** it holds what its language means, what
  every program on its platform shares (system calls, library functions that the library and the
  kernel fix alike), its compilers' code templates (those that the toolchain's compiler writes or
  its runtime holds) and the mechanisms for code it cannot read; a model, contract, proof or claim
  for one library or program, or a premise about one runtime's behaviour, is an application's, which
  requires the language by tag, though the language's tests, validations and manual may use a
  program as an example.

**To place a piece,** list the concepts its statement names, beyond Lean's own, then:

1. If one is a notion of one language, such as its syntax, its values or a reading of its
   specification, the piece goes to that language, in its semantics if it says what programs mean
   or in its kit if it serves the proofs about them, or to an application if it is about one
   library or program (above).
2. Otherwise it is FVM's, unless it is the one exception above, which its language stages. A new
   concept that some semantics would do without goes to the library of its subject, or starts one
   (`fvm/CONTRIBUTING.md`, "Adding a library"); any other piece, to the lowest layer or library
   that has every concept it names.
3. Wherever it goes, its instances and facts follow "How code is shaped".

## Reading the specification

- **Every source is pinned before it is read,** since a reading of a moving text cannot be checked
  again.
- **The sources are read in the package's order, and the first that decides wins:** the
  specification, with the standards it defers to (an answer, a set where it grants latitude,
  undefined behaviour where it says so); the pinned toolchain that turns programs into what runs,
  read in its source or, if closed, its output (a breach it acts on is undefined, a meaning it gives
  is the meaning); the reference, a reading made apart, read in its source and a run; else a refusal
  or a named deviation. The semantics gives no more undefined behaviour than this, nor less.
- **A reading goes clause by clause,** each attribute at the declaration and the call site, the data
  layout and the model of execution, one check per family, so that no copy misses a clause.
- **What the toolchain adds is over-approximated:** all that its release may add is allowed but what
  a reading of its source exempts (all the specification allows, if closed), since a list of known
  cases errs unsoundly; a run or an output shows that a behaviour exists, never that no other does.
- **A citation names its source at its pin** (`LangRef c46feed:n`, a manual section that FVM's
  stage `citations` checks), one from memory marked `[recalled]` and resting no claim until read
  there.
- **A settled reading is a row of the package's ledger,** with its deciding step, evidence and
  recheck command, so the next change finds it. **Where no source decides, the maintainers do.**

## Forms, trust, claims and evidence

- **The best end state, not the quickest form:** an exact form is taken even at the cost of proofs
  or requirers, since every proof inherits a cheaper form's gap; a refusal (a front-end rejection,
  `unsupported`) only bridges, as a known limit, and no review offers the cheaper form as simpler.
- **Exact where the specification decides,** and a model of unread code exact for its build by the
  pinned toolchain. A form that is not exact yet refuses (`unsupported`, a known limit), unless the
  maintainers name a deviation (next point); a deviation may only add undefined behaviour or
  behaviours, which keeps safety claims sound (FVM's manual, "Error kinds"), and a form that removes
  either is a bug.
- **A deviation is a named decision** of the maintainers, only where the exact form cannot be had,
  listed with its reason in the manual, such as a claim over sequentially consistent runs only,
  whose name says so; without it, a place not yet exact is a known limit.
- **A fix covers its class,** naming the rule it restores and fixing, or listing as known limits,
  every place where that rule applies the same way and every text that states the gap.
- **An assumption is about the outside:** a named assumption, a fact taken without proof under a
  listed name, concerns the toolchain, hardware, kernel, a library or inline assembly, never the
  code a claim is about, even a function under a library's name, since that assumes what the proof
  must show; so does each hypothesis of a claim.
- **Code the language cannot read is described by its attributes, contracts and named assumptions
  only,** a contract being a hypothesis of each claim using it, a model of such code exact for a
  named build or allowing more, and inline assembly bounded by its constraints, assumed honoured.
- **A program has one memory,** the language's, in FVM's memory layer: memory that another agent
  writes, such as the host, the operating system or a device, is part of it, never a second store
  beneath it kept in step with it, such as page tables, physical bytes, or a machine's registers or
  caches.
  Compiled code keeps no such agreement, and a second store would be a second way to hold memory,
  which every memory lemma would carry. State that FVM composes beside the memory inside the memory
  type, such as the operating system's, is no second memory.
- **The machine enters only where the specification hands a construct to the target,** such as
  inline assembly, a volatile access or a special register, and there its effect is stated in the
  language's terms: values, accesses to the language's memory, calls, errors. So the semantics
  needs no model of the machine to be sound.
- **The toolchain's lowering is a named assumption:** that the pinned toolchain turns the program
  into what runs as the specification and the package's readings say is taken without proof, under
  a name pinned to the toolchain's release, so that every claim states it. A known bug that breaks
  that meaning leaves the meaning as it is: a check that refuses the construct, or an `unsupported`
  answer on the cases the bug changes, keeps every claim off the programs that the bug breaks.
- **A claim says what its theorem proves** in every text that presents it, a tool's report such as
  `llvm2lean-run --assumptions` included, with its open hypotheses, model of execution and trust,
  since readers act on the text; a change to a statement updates every text that names it, and a
  text found to say more is corrected or listed as a known limit.
- **A claim's premises can hold:** each theorem about a program, and each main theorem, has a proved
  witness that its premises hold together on a run (generic: at a concrete instance); one whose
  premises hold on no run is no claim, its texts saying so, and a refuted one goes.
- **A claim is stated before it is proved,** in a draft pull request, with its open hypotheses,
  model of execution, trust and witness plan, so that review catches a statement weaker than meant.
- **One copy of each definition and each fact,** since a copy drifts: tests and validations run the
  path the semantics executes, or a theorem equates the copy; an unused declaration is removed or
  says why it stays; a fact the code holds is generated or pointed to.

## A design change

A change to a reading, a model of unread code, a claim or claim form, a deviation, a kind of
assumption, a mechanism, a piece's place or a package takes these steps, the maintainers' own
included, skipping one that does not apply with a line saying why; any other starts at step 8.

1. **Frame** the claim users will make, and search the rules, manual, ledger, known limits, FVM and
   the kit (for a package, "Building a language on FVM"), citing what settles it. *Stop:* none does.
2. **Read** the pinned sources ("Reading the specification"). *Stop:* they disagree past the order.
3. **Write the exact form first,** bridged by a refusal that names it, a coarser form only as a
   proposed deviation; check options against the frame. *Stop:* step 7's list, or a bug on `main`.
4. **State the claim with its witness plan** in the draft. *Stop:* no witness is possible.
5. **Try it where it is cheapest to be wrong,** saying which run shows what the toolchain or the
   hardware does, or that none ran. *Stop:* a run contradicts the specification (a ledger row).
6. **Have it reviewed against the sources** by a member or an agent run that did not write it, given
   the diff and the sources, not the conclusion; a second reader checks each finding. Whatever
   approval it needs, a change to a semantics (its definitions, readings or models) or to a claim's
   statement, a new claim's included, but not to a proof, a kit, a test or a text alone, merges
   only once its body ("Review" in the template) says who reviewed it and what they compared, since
   no gate checks a reading against its clauses or a claim against its statement (`AGENTS.md`, "Pull
   requests"). *Stop:* author and reviewer disagree.
7. **Put to the maintainers** what the rules leave: a tie the frame leaves, sources that disagree
   past the order, a choice between exact forms, a deviation, a kind of assumption, a mechanism, a
   package; their answer, recorded verbatim, covers only what it names. *Stop:* until it comes.
8. **Implement at a size a reviewer can compare with its texts.** *Stop:* it cannot be split so.
9. **Validate on what runs,** naming each verdict that moves. *Stop:* one moves unmeant.
10. **Write the lesson into the rules.**

**The design record**, in the pull request's body ("Design" in the template): the question in one
line; the pinned sources; the options, the exact form first, each with its departure from it
(none, sound, or a named deviation), the claims it gives, its size and whether it can be undone;
the frame check of each ("What a design must give"); the recommendation and why; the questions to
settle before the merge. Prior art is cited, never the reason for a choice: the specification is.

**One mechanism per job, and a new one starts as a design proposal:** a second way to do a job
(trust unread code, hold memory, end a run on a fault) only replaces or absorbs the first, since two
split every proof; a new mechanism opens as a pull request to the package's manual (its `README.md`
where it has none) with its design record, merged once the maintainers agree, before its
implementation, the manual marking it designed, not yet built.

**Agents** that design, implement or review a change take these steps, and also:

- read the rules at their worktree's head, and check the neighbour they copy against them;
- mark what they report `[read]`, `[run]`, `[inferred]` or `[recalled]`;
- check their own recommendation against the frame before presenting it;
- quote the maintainers' answer verbatim and act only on what it names, never on a paraphrase of it;
- pin the commit they reviewed, and check their findings again on `main` before acting on them;
- stop at a judgement call they were not asked to make, and report it.

**Changing these rules: a lesson goes into the rules in the change that applies it,** once (design
here, writing in `WRITING.md`, a package's own rule in its files); **a rule in any rule file names
what enforces it and holds of `main` when it merges,** its exceptions listed as known limits; a rule
found wrong goes by a change that forbids new uses and moves or lists the rest.
