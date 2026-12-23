# LLVeriM

Formal semantics of low-level languages in Lean 4, built on FVM, a formal virtual machine. FVM gives
languages one meaning of loops, calls, memory and threads, with the theorems about them proved
once; a language supplies a few parameters, such as its monad and its frame semantics, and gets
FVM's interpreter and program logics for its programs.

LLVeriM's goal is that properties of real code, such as that a function has no undefined
behaviour on any input, can be proved in Lean, by a person or an agent, against a semantics that
anyone can read, run and test. Its first language is LLVM IR, to which C, C++, Rust and other
languages compile.

## Status: work in progress

This is the first public release of work in progress. LLVM2Lean, the semantics of LLVM IR, is
tested against LLVM and compared on fragments of LLVM IR with another semantics, Vellvm in Lean,
but it is not yet complete, nor exact everywhere, and the packages change from release to release:

- **LLVM2Lean 0.4.1 has known wrong answers.** In 49 known cases it runs a module, or gives a value
  or an outcome other than undefined behaviour, where the right answer is undefined behaviour,
  another value, `unsupported` or a refusal, so a proof that such a run is safe can be false; the
  open known gaps of its semantics err the same way, and one gap its tests pin, an access of no
  byte under `memory(...)`, adds undefined behaviour instead. Its manual lists them (chapter
  Limits, "Known wrong answers of this release" and "Known gaps pinned by tests"). In about 30
  further cases it reports undefined behaviour, or an outcome Linux never gives, where the program
  is defined, so a bug claim can be false; the manual gives examples of these, not a list.
- **It does not model everything LLVM emits.** Its front end refuses some constructs it does not
  model, such as the vector reductions (`llvm.vector.reduce.*`) that loop vectorisation emits, and
  a run that reaches some others ends in `unsupported` (chapter Limits, "Constructs out of scope").
  It also rejects some valid programs where it cannot answer exactly (chapter Limits, "Valid
  programs the semantics rejects").
- **The agreement with Vellvm holds on fragments of LLVM IR, under stated premises.**
  `applications/vellvm-equiv/CLAIMS.md` says what its theorems state and what they do not, and
  `DIFFERENCES.md` beside it lists the disagreements found so far.
- **Interfaces may change.** FVM's provisional pieces may change in a release without a deprecated
  alias (`fvm/CONTRIBUTING.md`, "Stability tiers").

Read these before relying on a proof made with LLVeriM.

## Packages

The repository holds independent Lake packages, one per folder, each with its own versions, tags,
checks and documentation:

| folder | package | what it holds |
|---|---|---|
| `fvm/` | `fvm` | FVM: the core's generic layers, the libraries beside them, their tests and validation, and FVM's manual (`fvm/README.md`) |
| `llvm2lean/` | `llvm2lean` | LLVM2Lean: a semantics of LLVM IR on FVM, with its interpreter, proof kits, tests and validation against LLVM (`llvm2lean/README.md`) |
| `applications/svcomp/` | `svcomp` | SvComp: SV-COMP property adapters, proof libraries, and admission checker built on LLVM2Lean (`applications/svcomp/README.md`) |
| `applications/vellvm-equiv/` | `vellvm-equiv` | Theorems that LLVM2Lean and Vellvm in Lean, a port of Vellvm's executable semantics, agree on fragments F0 to F6 of LLVM IR (`applications/vellvm-equiv/CLAIMS.md`, "The fragments"), under stated premises and at stated oracles, with the Vellvm-in-Lean libraries it builds on; its main theorems are checked by `lake comparator` (`applications/vellvm-equiv/README.md`) |

Each language built on FVM is a package of its own, in a folder beside `fvm/`, and applications
built on those languages live in folders under `applications/`. Each requires FVM (and any
language package it builds on) at pinned releases and moves to newer ones when it chooses, so FVM
changes without breaking the languages, and each package changes without touching FVM. The rules
for FVM and for the language packages are in `fvm/CONTRIBUTING.md`. `AGENTS.md`, for the people
who change the repository and their coding agents, says which documents hold each package's rules,
and lists the rules that every change follows; `DESIGN.md` holds the design that every package
follows: how a design choice is made and how code is shaped.

## Requiring a package

A project requires one package of the repository from Git, with `subDir` naming its folder, at a
tag of that package, `<package>-v<version>`:

```toml
[[require]]
name = "fvm"
git = "https://github.com/mistral/LLVeriM.git"
rev = "fvm-v0.6.0"
subDir = "fvm"
```

Lake checks out the repository at that tag and builds only the modules that the project imports
from that package and from the packages it requires, such as the release of FVM that a language
requires; the other folders are not built.

## Documentation

Each package's manual is built from its `docs/` folder: `fvm/docs/README.md` says how to build FVM's
manual locally, and `llvm2lean/docs/README.md` LLVM2Lean's. The repository's documentation site,
with each package's documentation under the package's name, will be published later; its address
will be given then. Every package's manual follows the repository's writing guide, `WRITING.md`,
which also gives a language's manual its shape; `fvm/docs/WRITING.md` adds the rules of FVM's manual
alone.

## Contributions and maintenance

Mistral's Formal team maintains the repository. It holds the packages' releases: each package is
copied here at each of its release tags, from the team's own repository. The checks that the
documents here name, the workflows of `.github/workflows/`, and the pull requests they describe, are
that repository's; this one holds no workflow.

- **Issues are welcome.** A report that a semantics gives a wrong answer, a defined result where the
  right one is undefined behaviour or the reverse, is a major issue: it is listed among the
  package's known limits and fixed in a following release. LLVM2Lean lists its known wrong answers
  in its manual (Limits, "Known wrong answers of this release") and its other limits in
  `llvm2lean/AGENTS.md` ("Known limits"); svcomp in `applications/svcomp/AGENTS.md` ("Known
  limits"); vellvm-equiv in `applications/vellvm-equiv/CLAIMS.md` and `DIFFERENCES.md`. FVM has no
  list of its own for now: LLVM2Lean's manual (Limits) gives FVM 0.6.0's known wrong answers among
  its own and says which are FVM's.
- **Pull requests are not accepted for now,** since the repository holds copies of the releases;
  a fix proposed in an issue is welcome.
- **A security vulnerability** is reported privately, as `SECURITY.md` says.

## Licence

The repository's own code and text are under the Apache License 2.0 (`LICENSE`). Material that a
package holds from another project keeps its licence, and the package's `THIRD-PARTY.md` lists
each item with its source, its licence and the changes made, with the licence texts beside it. In
`applications/vellvm-equiv/`, the libraries of Vellvm in Lean translate Vellvm and the Rocq
developments it builds on file by file, so each translated file keeps its source's licence (MIT,
LGPL-2.1, LGPL-3.0, BSD-2-Clause or Apache-2.0) and says so at its top.
