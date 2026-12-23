# Writing the manuals

A chapter's explanation is a textbook chapter: it makes a complex topic and its design understood
by a capable reader who was not part of the design. Its reference part lists the declarations.
This guide is for anyone who writes or reviews the explanation in the manual of any package of the
repository: FVM's, in `fvm/docs/`, or a language's, in the `docs/` folder of its package.

The guide holds the rules that every manual follows. A package may add a guide of its own,
`docs/WRITING.md` in its folder, for the rules of its manual alone: FVM's, `fvm/docs/WRITING.md`,
keeps FVM's text generic and gives the shapes of a layer's and a library's chapter. The shape of a
language's manual is in "A language's manual" below. `fvm/docs/README.md` says how to build FVM's
manual and how its markup works.

## What the explanation is for

- **It explains the design; it does not enumerate.** The reader should come away knowing the
  problem the chapter's subject solves, its central idea, how its parts fit, and why each part is
  as it is.
  Lists of declarations, lemma families, field-by-field detail and side facts belong in the
  Reference.
- **Name a declaration only when the argument needs it**, as a checked `{name}`. Most sections need
  at most two or three.
- **Every design choice comes with its reason:** what goes wrong without it, and the alternative
  it rejects. Where a choice looks odd, answer the reader's objection in place.
- **Reasons, not history.** No development history, project names or development plans, but
  for a new mechanism's design proposal (`DESIGN.md`, "One mechanism per job, and a new one starts
  as a design proposal"), which the manual marks as designed, not yet built, until its code merges.
- **Connect the chapter** to what it builds on and to what builds on it, in its manual and in
  FVM's.

## A language's manual

A language's manual is about one language, so it names it, where FVM's chapters speak of "a
language" (`fvm/docs/WRITING.md`). It cites the language's specification for what the language
means, and points to FVM's manual for what FVM provides rather than explaining it again: a term or
a result of FVM's gets, at its first use, a phrase that says what it is and a link to FVM's manual,
as a term from another chapter does ("Form").

**Cite the specification by its pinned version and section**, the version that the semantics
implements, such as "ISO/IEC 9899:2011, 6.5.6", and a section by its heading where the
specification numbers none; never by a URL alone: a URL that names no version
shows whatever text is current, which changes with each release, and the citation then points at
rules that the semantics may not implement. A link may go with the version and the section, to
the text of that version.

The manual's recommended shape, in this order:

1. **How to verify a program with the language:** the first page a user reads. It takes one small
   program from its source to a proved property, step by step, and links each step to the chapter
   that explains it.
2. **The semantics, by the specification's chapters**, in the specification's order, so that a
   reader who knows the specification finds each rule where they would look for it. Each rule
   cites the section it implements, at the pinned version. With the rules go:
   - a *coverage table*: for each section of the specification, or each construct in it, whether
     the semantics models it, refuses it statically (the front end rejects a program that uses
     it), or does not support it at run time (the program is accepted, and a run that reaches the
     construct ends in an error of kind `unsupported`, about which the semantics makes no claim);
   - a *log of readings*: where the specification is unclear, the reading the semantics chose,
     with its reason;
   - a *list of deviations*: each place where the semantics departs on purpose from the exact
     form, in the sound direction, with its name and its reason (`DESIGN.md`, "A deviation is a
     named decision").
3. **What the language takes from FVM:** the libraries it picks, and its choices among FVM's
   parameters (classifiers, fault kinds, the race rule, mode classes, progress), each with its
   reason and a link to the part of FVM's manual that explains the parameter.
4. **Fidelity:** how the semantics is validated against an outside reference: a test suite,
   hardware, a reference interpreter or compiler. The validations are in the package's
   `<Lang>/Validations/` (`fvm/CONTRIBUTING.md`, "Language packages").
5. **Proofs:** worked examples of verifying programs.
6. **Limits:** what the semantics and its validation do not give, gathered in one place.
7. **A reference:** a section per module, in a part of its own, since the chapters follow the
   specification rather than the modules.
8. **A glossary** of the language's own terms; a term of FVM's links to its entry in FVM's
   glossary rather than being defined again.

The first page and the worked examples show proofs, where an explanation shows statements
("Examples"): their subject is how a proof about a program goes, and the docs build elaborates
their Lean blocks, so a proof that stops working fails the build. A manual that credits ideas taken
from other work has a Credits chapter before its glossary, as FVM's does ("House rules").
Everything else in this guide holds for a language's manual too.

## Examples

- **An example is there to make an abstract or complex concept understood.** Use one where the
  concept is hard to grasp from its definition. A simple concept needs none.
- **An example is a computation:** a request answered at a state, a step of the machine, a run, a
  proof about a small program. A type instance alone shows little.
- **The type class or structure comes first, then any instance of it.** A motivating program may
  come before the abstraction; an instance never does.
- **Say what each parameter is** before an instance or an example uses a definition with several
  parameters: a reader cannot match `MemModel Mem Nat (Nat × Nat) …` to roles never named.
- **Keep it minimal** and next to the concept it shows. Announce what it shows, and say afterwards
  what to notice.
- **Do not build a scaffold.** No instance whose laws are proved in the chapter, no example that
  instantiates every definition. One small running example may recur where it helps; a second
  appears only where it shows a different structure.
- **Introduce a running example as one** where it first appears, under a bold run-in label: what
  it is, that it recurs, and where. Otherwise the reader cannot tell the example from the design.
- **Show statements, not proofs.** A proof script belongs in the tests, which the Reference names.

## Form

- **One point per paragraph**, stated in its first sentence; three to five sentences, never more
  than about seven. Split a paragraph that does two things.
- **Structure over density:** lists for parallel items (cases, requirements, differences), prose
  for arguments, tables to compare options or to show how parts fit, never as a catalogue.
- **Define a term where it is introduced**, in italics, by what it does. Use one word for one
  concept throughout the manual.
- **Set up the situation a section assumes** before relying on it: if a rule matters because
  other code runs between a program's steps, say first who runs it and when.
- **A term from another chapter** gets, at its first use, a phrase that says what it is and a
  link to its home; the chapter does not define it again.
- **Overview sections** (the main ideas, a chapter's opening) give the idea in plain words,
  without the terms defined further on and without defining them there; the link is enough.
  Their reader has not met the terms yet, and the details belong to the sections they link to.
- **Signpost:** a descriptive heading per concept; bold run-in labels for the steps of a long
  section.
- **Size:** what the chapter's concepts need to be explained, usually 4,000–7,000 words of
  explanation. Inventory (lists of lemmas, field-by-field detail) goes to the Reference, not into
  the explanation.

## House rules

- FVM's core and its libraries are two parts: "the core" is FVM's layers, and a library is never
  called a layer. A group of libraries is named apart from the core's layer of the same subject
  ("the Memory libraries", "the memory layer"), and a library apart from the concepts of the core
  and of other libraries (the library Weak memory models, the _graph model_ of the Concurrency
  libraries).
- One home per idea; link to it elsewhere with `{ref}`. A count or a list that the code holds
  (modules, forms, cases) comes from a generated table or stays out of the text: "the forms that
  the checker accepts", not their number (`DESIGN.md`, "One copy of each definition and each
  fact").
- Mainstream names of a package's own concepts appear only in its manual's Glossary; credits for
  borrowed ideas go in the manual's Credits chapter and in the code's `**Credits.**` paragraphs,
  never as glosses in the text.
- A name the text takes from the literature (SC, RC11) says at its first use what it stands for
  and where it comes from, even when that is one language or instruction set; the field's usual
  term for a chapter's subject (weak memory models) appears once, in the chapter's opening. A reader
  who knows the field should recognise it.
- No paragraph opens with a question.
- A Lean class is a "type class".
- "Above" and "below" refer only to call depth and to the definedness order.
- Every Lean constant in the text is a checked `{name}`; module names and expressions are plain
  code.
- A heading that the code or another chapter cites keeps its text and its tag (in FVM,
  `scripts/citations.py` checks the code's citations).

## Writing and checking a chapter

1. **A concept map first.** Before writing, list the sections: for each, the one idea, why the
   design needs it, its central names, whether it needs an example and what that example shows,
   and a word budget. Check the map against this guide and the package's own.
2. **Write** to the map.
3. **Check accuracy:** every claim against the code, with attention to "only", "every", "always",
   "iff" and "never", and each sentence that presents a theorem against its statement: its
   hypotheses, its model of execution and what it trusts (`DESIGN.md`, "A claim says what its
   theorem proves"). Compressing a claim is the usual way it becomes false. Where the text and the
   code disagree, the text is wrong: correct it to the code.
4. **Check understanding:** a reader who did not write the chapter reads the rendered page and
   states, without the code, the problem, the central idea and how the parts fit, and names every
   paragraph that was hard to follow. Fix those paragraphs.
5. **Check the build:** the package's checks (in FVM, `sh scripts/check.sh`) and the docs build
   with no warning lines.

## Sources

The rules follow the explanation and reference modes of [Diátaxis][dx], and the practice of
[Software Foundations][sf], [Iris from the ground up][igu] and the [Iris lecture notes][iln],
[Theorem Proving in Lean 4][tpil] and [Functional Programming in Lean][fpil]. The paragraph rule
follows Google's [Technical Writing One][gtw].

[dx]: https://diataxis.fr/explanation/
[sf]: https://softwarefoundations.cis.upenn.edu/plf-current/Hoare.html
[igu]: https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf
[iln]: https://iris-project.org/tutorial-pdfs/iris-lecture-notes.pdf
[tpil]: https://lean-lang.org/theorem_proving_in_lean4/Type-Classes/
[fpil]: https://lean-lang.org/functional_programming_in_lean/
[gtw]: https://developers.google.com/tech-writing/one/paragraphs
