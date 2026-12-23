import VersoManual
import LLVM2LeanManual.Reference.Modules

open Verso.Genre Manual

#doc (Manual) "Reference" =>
%%%
tag := "reference"
%%%

This part lists the code: every module of LLVM2Lean's libraries and executables, each with the
title of its module docstring and a link to the chapter that explains it. The chapters follow
LangRef rather than the code, so the modules of one directory are explained in many chapters, and
a chapter reads modules from many directories: those of `LLVM2Lean/IR/Sem/` are explained in most
chapters of {ref "semantics"}[the semantics]. The Reference is the way back from a module to its
explanation.

*What it lists.* The modules of five libraries: `LLVM2Lean`, the front end
(`LLVM2Lean/Frontend/`) and the semantics with its program logic and its walks (`LLVM2Lean/IR/`),
whose root module `LLVM2Lean` imports both; `FrameWrap`, the wrappers of a frame semantics, of
which the semantics uses `withJump` for its non-local jumps (`LLVM2Lean/FrameWrap/`); `LLVMKit`,
the proof kit's half that knows LLVM (`LLVM2Lean/Kit/`); `ProofKit`, its generic half
(`LLVM2Lean/ProofKit/`); and `Interp`, the interpreter. Then the roots of the executables: `Interp`
for `llvm2lean-run`, `MainElabRun` for `ll-elab`, which elaborates `.ll` files and reports,
`MainRoundTrip` for `ll-roundtrip`, which prints a parsed module back, and `MainTest` for
`llvm2lean_test`, the driver of `lake test`.

The tests and the validations are not listed module by module. `LLVM2Lean/Tests/` holds the tests,
where `LLVM2Lean/Tests/X` tests the module `LLVM2Lean/X`, and in folders of its own the kits'
tests, the bench proofs and the case studies, which {ref "examples"}[Worked examples] draws on.
`LLVM2Lean/Validations/` holds the comparisons with an outside reference, which
{ref "fidelity"}[Fidelity] explains. A module's entry names its test when it has one.

*How it is made.* The list is generated, so that it cannot fall behind the code. The script
`llvm2lean/scripts/reference.py` reads the modules off the package, the title of each from its
module docstring, and its chapter from the table `llvm2lean/scripts/reference/homes.tsv`, which
gives every module, by name, the tag of the chapter that explains it. The chapters' titles, tags
and order it reads from the manual itself, so a renamed chapter needs no edit of the script. Run
with `--check`, the script writes nothing: it fails when the list on file differs from the one it
generates, when a module has no docstring or no row in the table, when a row names a module that
no longer exists or a tag that is no chapter's, and when a title still cites a section once its
parenthesised citations are dropped. A new module therefore needs a module docstring and a row
before the check passes.

*How to read an entry.* The list has a section per chapter that explains some module, in the
manual's order, headed by the chapter's title. In it come the chapter's modules, in the order of
their names, each in a section of its own headed by its Lean name; the name gives the file:
`LLVM2Lean.IR.Sem.Env` is `llvm2lean/LLVM2Lean/IR/Sem/Env.lean`. The entry's text is the title of
the module's docstring, the heading of its first `/-!` block or else its first sentence, without
the citations it holds in parentheses, of LangRef, C17, LLVM's parser or this manual: the link
after it, to the chapter that explains the module, stands for them. Last comes the module's test,
`LLVM2Lean.Tests.X` for `LLVM2Lean.X`, when that file exists; tests on other paths are not named.

A module that serves several chapters is listed once, under the chapter that explains most of
what it holds; the others cite it where they need it. Each module's section has the tag
`reference-` followed by the module's name in lower case without its dots, so that a chapter can
link one module: {ref "reference-llvm2leanirsemenv"}[`LLVM2Lean.IR.Sem.Env`] is the module of
external calls, and its tag is `reference-llvm2leanirsemenv`. The title is all the Reference
gives of a module; for what it declares, read its source, where the module docstring goes on
past its title.

{include 0 LLVM2LeanManual.Reference.Modules}
