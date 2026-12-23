# The LLVM2Lean manual

The documentation of LLVM2Lean is a [Verso](https://github.com/leanprover/verso) manual, in the
form of FVM's (`../../fvm/docs/`). This directory is its source: a Lake package of its own, which
depends on Verso and on the package `llvm2lean`, its parent folder, so LLVM2Lean itself never
depends on Verso. Its shape and its rules are the repository's `WRITING.md`, section "A language's
manual".

The chapters, by file under `LLVM2LeanManual/` (the front page is `LLVM2LeanManual.lean`, tag
`llvm2lean`), with their tags:

| file | tag | chapter |
|---|---|---|
| `HowToVerify.lean` | `how-to-verify` | How to verify a program with LLVM2Lean |
| `Semantics.lean` | `semantics` | part, The semantics, in the Language Reference's order |
| `Semantics/Machine.lean` | `semantics-runs-and-the-machine` | Runs and the machine |
| `Semantics/FrontEnd.lean` | `front-end` | Reading a module |
| `Semantics/Modules.lean` | `modules` | Modules and global values |
| `Semantics/Attributes.lean` | `attributes` | Attributes and operand bundles |
| `Semantics/Memory.lean` | `memory` | Memory |
| `Semantics/Pointers.lean` | `pointers` | Pointers |
| `Semantics/MemoryModel.lean` | `memory-model` | The memory model and atomic orderings |
| `Semantics/Threads.lean` | `threads` | Threads and GPU launches |
| `Semantics/FloatingPoint.lean` | `floating-point` | Floating point |
| `Semantics/TypesAndValues.lean` | `types-and-values` | Types and values |
| `Semantics/Metadata.lean` | `metadata` | Metadata |
| `Semantics/Instructions.lean` | `instructions` | sub-part, Instructions |
| `Semantics/Instructions/Step.lean` | `instructions-how-an-instruction-runs` | How an instruction runs |
| `Semantics/Instructions/Operations.lean` | `operations` | Terminators and value operations |
| `Semantics/Instructions/MemoryAccess.lean` | `memory-access` | Memory access and addressing operations |
| `Semantics/Instructions/ConversionsAndOther.lean` | `conversions` | Conversion and other operations |
| `Semantics/Instructions/Calls.lean` | `calls` | Calls |
| `Semantics/Intrinsics.lean` | `intrinsics` | Intrinsic functions |
| `Semantics/Library.lean` | `library` | Library functions |
| `Semantics/Coverage.lean` | `coverage` | Coverage |
| `Semantics/Readings.lean` | `readings` | Readings of LangRef |
| `Semantics/Jumps.lean` | `jumps` | Non-local jumps |
| `FromFVM.lean` | `from-fvm` | What LLVM2Lean takes from FVM |
| `Fidelity.lean` | `fidelity` | Fidelity |
| `Proofs.lean` | `proofs` | part, Proofs |
| `Proofs/ProgramLogic.lean` | `program-logic` | The program logic |
| `Proofs/Ownership.lean` | `ownership` | Owned memory |
| `Proofs/Progress.lean` | `progress` | Termination and progress |
| `Proofs/Refinement.lean` | `refinement` | Refinement |
| `Proofs/Kits.lean` | `kits` | The proof kits |
| `Proofs/Examples.lean` | `examples` | Worked examples |
| `Limits.lean` | `limits` | Limits |
| `Reference.lean` | `reference` | part, Reference: a section per module |
| `Reference/Modules.lean` | `reference-modules-by-chapter` | Modules by chapter, generated |
| `Credits.lean` | `credits` | Credits |
| `Glossary.lean` | `glossary` | Glossary |

`Main.lean` is the executable `llvm2lean-manual`, which renders the HTML: a page for the front
page, each part, the instructions sub-part and each chapter (`groupTags` lists the parts that hold
chapters).

A section's tag is its chapter's tag, a hyphen, and the heading in lower case with spaces as
hyphens and punctuation removed, as in FVM's manual (`../../fvm/docs/README.md`, "Editing"), and it
keeps its tag when its heading changes.

## Citations in the Lean sources

The package's comments and docstrings cite the manual as `(docs: <chapter>, "<section heading>")`,
as FVM's do (`../../fvm/docs/README.md`, "Citations in the Lean sources"): the chapter is a
citation name from the table below, and the heading is quoted verbatim from that chapter, without
its backquotes. A chapter's citation name is its title without a leading "The", in lower case
except for names such as LLVM2Lean, LangRef, FVM and GPU; a title therefore holds no comma. A new
chapter gets a row here, and a chapter whose title changes gets the new name here and in every
citation of it. FVM's `scripts/citations.py` checks the citations against this table and the
chapters' headings.

| citation name | file |
|---|---|
| `LLVM2Lean documentation` | `LLVM2LeanManual.lean` |
| `how to verify a program with LLVM2Lean` | `LLVM2LeanManual/HowToVerify.lean` |
| `semantics` | `LLVM2LeanManual/Semantics.lean` |
| `reading a module` | `LLVM2LeanManual/Semantics/FrontEnd.lean` |
| `modules and global values` | `LLVM2LeanManual/Semantics/Modules.lean` |
| `attributes and operand bundles` | `LLVM2LeanManual/Semantics/Attributes.lean` |
| `memory` | `LLVM2LeanManual/Semantics/Memory.lean` |
| `pointers` | `LLVM2LeanManual/Semantics/Pointers.lean` |
| `memory model and atomic orderings` | `LLVM2LeanManual/Semantics/MemoryModel.lean` |
| `threads and GPU launches` | `LLVM2LeanManual/Semantics/Threads.lean` |
| `floating point` | `LLVM2LeanManual/Semantics/FloatingPoint.lean` |
| `types and values` | `LLVM2LeanManual/Semantics/TypesAndValues.lean` |
| `metadata` | `LLVM2LeanManual/Semantics/Metadata.lean` |
| `instructions` | `LLVM2LeanManual/Semantics/Instructions.lean` |
| `terminators and value operations` | `LLVM2LeanManual/Semantics/Instructions/Operations.lean` |
| `memory access and addressing operations` | `LLVM2LeanManual/Semantics/Instructions/MemoryAccess.lean` |
| `conversion and other operations` | `LLVM2LeanManual/Semantics/Instructions/ConversionsAndOther.lean` |
| `calls` | `LLVM2LeanManual/Semantics/Instructions/Calls.lean` |
| `intrinsic functions` | `LLVM2LeanManual/Semantics/Intrinsics.lean` |
| `library functions` | `LLVM2LeanManual/Semantics/Library.lean` |
| `coverage` | `LLVM2LeanManual/Semantics/Coverage.lean` |
| `readings of LangRef` | `LLVM2LeanManual/Semantics/Readings.lean` |
| `non-local jumps` | `LLVM2LeanManual/Semantics/Jumps.lean` |
| `what LLVM2Lean takes from FVM` | `LLVM2LeanManual/FromFVM.lean` |
| `fidelity` | `LLVM2LeanManual/Fidelity.lean` |
| `proofs` | `LLVM2LeanManual/Proofs.lean` |
| `program logic` | `LLVM2LeanManual/Proofs/ProgramLogic.lean` |
| `owned memory` | `LLVM2LeanManual/Proofs/Ownership.lean` |
| `termination and progress` | `LLVM2LeanManual/Proofs/Progress.lean` |
| `refinement` | `LLVM2LeanManual/Proofs/Refinement.lean` |
| `proof kits` | `LLVM2LeanManual/Proofs/Kits.lean` |
| `worked examples` | `LLVM2LeanManual/Proofs/Examples.lean` |
| `limits` | `LLVM2LeanManual/Limits.lean` |
| `reference` | `LLVM2LeanManual/Reference.lean` |
| `credits` | `LLVM2LeanManual/Credits.lean` |
| `glossary` | `LLVM2LeanManual/Glossary.lean` |

## Build

From this directory, with the toolchain of `lean-toolchain` (the package's):

```sh
lake build                 # fetches Verso, builds it, LLVM2Lean's library and the manual
lake exe llvm2lean-manual  # writes the HTML to _out/html-multi/
```

The build passes when it exits 0 with no warning line in its output. The semantics part imports
the library `LLVM2Lean`, so the first build builds it and FVM: run it on a machine sized for it
(`../AGENTS.md`, "Checks": with `LEAN_NUM_THREADS=4`, the library alone peaks at 5.7 GiB). After
that, editing a chapter rebuilds that chapter and the modules that import it. Three preparations,
all in ignored files:

- **Packages without network access.** Lake fetches nothing when each package of
  `lake-manifest.json` is already in `.lake/packages/` at its `rev`. A machine that cannot reach
  GitHub gets that folder beforehand: a clone of each package at its revision, or a copy of FVM's
  manual's `../../fvm/docs/.lake/packages/`, whose manifest pins the same Verso, `subverso`,
  `MD4Lean`, `Cli`, `illuminate` and `plausible`.
- **FVM from the checkout.** When the repository's `fvm/` holds the release that
  `../lakefile.toml` requires, `.lake/package-overrides.json` builds against it rather than a clone
  of the repository; Lake applies the root package's overrides to every dependency, LLVM2Lean's
  `fvm` included:

  ```json
  {"schemaVersion": "1.3.0",
   "packages": [{"type": "path", "name": "fvm", "dir": "../../fvm", "inherited": false}]}
  ```
- **FVM's cross-references.** Links into FVM's manual are Verso's cross-document references
  (`{ref "tag" (remote := "fvm")}`), declared in `verso-sources.json`: rendering reads FVM's
  cross-reference file, `../../fvm/docs/_out/html-multi/xref.json`, so FVM's manual is rendered
  first, from `../../fvm/docs/` (`lake build && lake exe fvm-manual`, its README). To render against
  another rendering of FVM's manual, pass a copy of `verso-sources.json` whose `local` source names
  that `xref.json`: `lake exe llvm2lean-manual --remote-config FILE`. The links point to `/fvm/` on
  the published site, where FVM's manual sits beside this one.

## View

Serve the output over HTTP (links between pages do not work from `file://` URLs):

```sh
python3 -m http.server 8000 -d _out/html-multi
```

and open <http://localhost:8000/>.

## Editing

The markup is Verso's, as in FVM's manual (`../../fvm/docs/README.md`, "Editing"): name a
declaration as ``{name}`LLVM2Lean.name` ``, so that the build fails if it does not exist, and link
a term of FVM's to FVM's manual with `{ref "tag" (remote := "fvm")}`.

Cite the Language Reference at the pinned commit, `c46feed`, by heading, since it numbers no
sections: LangRef `c46feed`, "Poison Values". The code cites it by line at the same commit
(`../AGENTS.md`, "The pinned specification"); the manual cites the heading that holds those lines.
`UndefinedBehavior.md` and `Atomics.md` are cited the same way, and C17 and POSIX by section, as
the code cites them (C17 7.22.3).

The first page and the worked examples show proofs, which the build elaborates; the other chapters
show statements.
