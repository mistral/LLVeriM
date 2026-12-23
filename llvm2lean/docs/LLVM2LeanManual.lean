import VersoManual
import LLVM2LeanManual.HowToVerify
import LLVM2LeanManual.Semantics
import LLVM2LeanManual.FromFVM
import LLVM2LeanManual.Fidelity
import LLVM2LeanManual.Proofs
import LLVM2LeanManual.Limits
import LLVM2LeanManual.Reference
import LLVM2LeanManual.Credits
import LLVM2LeanManual.Glossary

open Verso.Genre Manual

#doc (Manual) "LLVM2Lean documentation" =>
%%%
tag := "llvm2lean"
shortTitle := "LLVM2Lean"
%%%

LLVM2Lean gives LLVM IR a meaning in Lean. It is a semantics of LLVM IR on
{ref "fvm" (remote := "fvm")}[FVM], the formal virtual machine: a front end reads a module of
textual LLVM IR, a `.ll` file, and elaborates it into Lean, where it is given the meaning that
LLVM's Language Reference gives it, undefined behaviour and poison included, for sequential
programs, multi-threaded programs and GPU kernels. That the two meanings agree is validated
against LLVM's tools, not proved, and this release's known exceptions are listed in
{ref "limits"}[Limits]. An interpreter, `llvm2lean-run`, runs a module and reports
its outcome: a return value, undefined behaviour with the rule that makes it so, or `unsupported`
where the semantics cannot be exact. Since the semantics runs on FVM, FVM's program logic and
LLVM2Lean's proof kits prove theorems about a module's functions, such as the absence of undefined
behaviour on every input.

*The specification.* LLVM's Language Reference, the file `llvm/docs/LangRef.md` of the repository
llvm/llvm-project at commit `c46feed91da4bfa391118cbb7ad2a85f351f5fde` of its `main` branch, with
`UndefinedBehavior.md` and `Atomics.md` at the same commit. No release of LLVM carries that text
yet, so the tools of LLVM 23.1.6 serve as the reference implementation. The Language Reference
numbers no sections: this manual cites it by commit and heading, as LangRef `c46feed`, "Poison
Values". For the functions of the C library that a module calls, the semantics follows C17
(ISO/IEC 9899:2018) and POSIX.1-2024, cited by section.

*Who it is for.* This manual is for people who verify programs compiled to LLVM IR with LLVM2Lean,
and for those who review its semantics. It assumes Lean 4 and LLVM IR; for FVM it points to FVM's
own manual.

*Where to start.* {ref "how-to-verify"}[How to verify a program with LLVM2Lean] takes one small C
function from its source to a proof that it has no undefined behaviour. {ref "semantics"}[The
semantics] follows the Language Reference, in its order. Then come
{ref "from-fvm"}[what LLVM2Lean takes from FVM], {ref "fidelity"}[how it is validated],
{ref "proofs"}[how proofs go] and its {ref "limits"}[limits].

*This release's known errors.* This release answers wrongly in known cases, and a proof about a
module that meets one can be false of the program a processor runs:
{ref "limits-known-wrong-answers"}[Known wrong answers of this release] and
{ref "limits-known-gaps-pinned-by-tests"}[Known gaps pinned by tests] list them.

{include 0 LLVM2LeanManual.HowToVerify}

{include 0 LLVM2LeanManual.Semantics}

{include 0 LLVM2LeanManual.FromFVM}

{include 0 LLVM2LeanManual.Fidelity}

{include 0 LLVM2LeanManual.Proofs}

{include 0 LLVM2LeanManual.Limits}

{include 0 LLVM2LeanManual.Reference}

{include 0 LLVM2LeanManual.Credits}

{include 0 LLVM2LeanManual.Glossary}
