import VersoManual
import LLVM2Lean
import LLVM2LeanManual.Semantics.CoverageTable

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Coverage" =>
%%%
tag := "coverage"
%%%

LLVM's Language Reference, LangRef, defines more than LLVM2Lean gives a meaning to. This chapter
gives each section of LangRef, at the commit `c46feed` that the manual cites
({ref "semantics-citing-langref"}[Citing LangRef]), and each construct defined there a status: the
semantics models it, the front end refuses or drops it, a run that reaches it ends in
`unsupported`, or it is not about semantics. One rule decides: undefined behaviour where LangRef,
C17, C++ or POSIX says so, or where LangRef states a guarantee whose breach LLVM's optimiser acts
on, and otherwise an exact meaning or `unsupported`
({ref "coverage-exact-or-unsupported"}[Exact, or `unsupported`]). A script reads the table off the
code ({ref "coverage-how-the-table-is-made"}[How it is made]).

# How to read the table
%%%
tag := "coverage-how-to-read-the-table"
%%%

The table follows LangRef's order, in parts named after its top-level sections, then has a part
each for `UndefinedBehavior.md`, `Atomics.md` and the C and C++ library functions the semantics
runs, with a last row for every other external function. A row gives a heading or a construct, its
status, its cases and notes, and the section that explains it. The five statuses
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]) and a mark:

:::table +header
*
  * status
  * meaning
*
  * modelled
  * the semantics gives it its meaning; the modelled constructs are the fragment
*
  * refused
  * the front end rejects a module that uses it, before any run
    ({ref "front-end-what-the-front-end-refuses"}[What the front end refuses])
*
  * `unsupported`
  * a run that reaches it ends in `unsupported`, about which the semantics claims nothing; in the
    cases column, the uses listed do, in its row or under the heading that decides them; a use
    whose message the script does not read is missing
    ({ref "coverage-how-the-table-is-made"}[How it is made])
*
  * dropped
  * the front end checks it, then removes it, so no run sees it
    ({ref "front-end-what-the-front-end-drops"}[What the front end drops])
*
  * not about semantics
  * LangRef's prose, or a note for the code generator, the linker or a debugger: nothing a run
    could reach
*
  * untestable on LLVM 23.1.6
  * added to a modelled status: LLVM 23.1.6, the release whose tools the differential test runs,
    lacks the construct; in the cases, followed by a feature, it lacks that part of it
    ({ref "limits-features-untestable-on-the-llvm-release"}[Limits])
:::

The rows take these forms:

:::table +header
*
  * the row reads
  * meaning
*
  * a heading, with one status
  * the status of the heading's own text, or, for a heading that sends to another document (such
    as Debugger Intrinsics), of the constructs described there; each of its subheadings has a row
    of its own
*
  * a heading, with counts such as `6 refused, 4 modelled`
  * the entries under the heading, by status: the constructs LangRef lists there and its `####` and
    `#####` subheadings; an entry that names several constructs, such as `linkonce_odr` with
    `weak_odr`, counts once
*
  * a heading, with `refused; constructs: 10 refused`
  * the heading's own status, then its entries' counts
*
  * `↳` and a construct
  * an entry whose status differs from the most common one under its heading, or that has cases or
    notes; the entries not listed have that most common status and neither (in the library part,
    every entry is listed)
*
  * `↳ private, internal`, `↳ malloc to nearbyintf (6)`
  * neighbouring entries of one status and cases, merged; a range names the first and the last
*
  * a name without `↳`
  * a `##` or `###` subheading of LangRef, such as `llvm.used` under Intrinsic Global Variables
*
  * `refused:` or `unsupported:` in the cases
  * the uses refused, or `unsupported`, within the row; the rest of the cell is notes. A use sits
    under the heading of LangRef that decides it: a load from a dead stack object whose address a
    live one holds under Object Lifetime, not `load`, whose row names such headings
*
  * `(GPU mode)`, `(--require-target)`
  * a case under an option: the GPU mode reads CUDA kernels for NVIDIA's GPUs
    ({ref "threads-gpu-kernels-in-the-front-end"}[Threads and GPU launches]); the proof modes
    `--require-target` and `--require-no-alias-md` refuse a module that does not state its target
    or that carries alias metadata ({ref "front-end-modules-in-proofs"}[Modules in proofs])
*
  * `not parsed`
  * the parser does not know the name, so a module that uses it is refused
*
  * the last column
  * the first section of the row's chapter that cites its heading, sometimes only in passing;
    without one, for a construct, a section of another chapter that cites it or its heading's link,
    and for a heading, its chapter; some library functions link instead the section of their
    family, such as The thread library
:::

Under Linkage Types, the row reads `6 refused, 4 modelled`; listed are `private`, `internal`,
`linkonce_odr`, `weak_odr` and `external`, modelled, and `appending`, refused, with a note: it is
dropped on `llvm.used` and `llvm.compiler.used`. The other five refused linkages, `weak`,
`linkonce`, `common`, `extern_weak` and `available_externally`, are not listed, since refused is
the most common status there and they have no notes.

Modelled means that the semantics gives the construct a meaning, which is LangRef's but for the
named deviations and the known gaps ({ref "coverage-exact-or-unsupported"}[Exact, or
`unsupported`]).

## Exact, or `unsupported`
%%%
tag := "coverage-exact-or-unsupported"
%%%

The semantics reports undefined behaviour (UB, an outcome that stops the run at the step that breaks
a rule: {ref "semantics-undefined-behaviour-is-an-outcome"}[Runs and the machine]) where LangRef,
C17 (ISO/IEC 9899:2018), C++ (ISO/IEC 14882:2020) or POSIX.1-2024 makes the behaviour undefined, and
where LangRef states a guarantee whose breach LLVM 23.1.6's optimiser acts on
({ref "readings-readings-checked-against-llvms-optimiser"}[Readings]). Elsewhere it gives the text's
meaning exactly, or the front end refuses the module, or the run ends in `unsupported`, the end on
which FVM, the framework under the semantics, makes no claim
({ref "memory-layer-error-kinds" (remote := "fvm")}[FVM's error kinds]). Where the text reads two
ways and no pass acts on either reading, llubi, LLVM's interpreter that reports UB, settles it; the
answer is `unsupported` only where LLVM's code gives no answer or a run cannot decide whether a
guarantee holds ({ref "readings-how-a-reading-is-chosen"}[Readings]).

The rule serves the safety proofs, which rule out UB and `unsupported` alike. Where the semantics
cannot be exact, a proof fails rather than hold of a meaning LLVM does not give, but for the
exceptions below. UB where the optimiser acts on a guarantee keeps a proof from certifying a
program that `-O2` breaks; UB anywhere else would report bugs in programs that LLVM compiles as
their authors meant.

The rule has three kinds of exception. Named deviations, readings recorded with their reasons,
depart from LLVM's code: three add UB or poison that neither the text nor LLVM's code gives, as
reading `undef` as poison does, and two answer `unsupported`, a pointer loaded from pointer
fragments mixed with other bytes, out of order or of several pointers as an aggregate's or a
vector's leaf or from a parameter's pointer, and volatile accesses other than of a scalar of 1, 2,
4 or 8 bytes ({ref "readings-deviations-that-add-undefined-behaviour"}[Readings]). A safety proof
stays sound under the alignment rule, since a program without UB under a stronger rule has none
under LangRef's, and under the two that answer `unsupported`, which every safety claim rules out.
Under those that give poison, `undef` read as poison and the `initializes` rule, it stays sound only
where each later operation respects the order of values, which is proved for some operations and not
for others, floating point, pointer arithmetic and calls among them
({ref "limits-unproved-obligations"}[Limits, "Unproved obligations"]). The cost of each deviation is
the valid programs it rejects. Known gaps remove UB that LangRef states, which is not sound either:
a proof could hold of a run that LangRef makes undefined. The few there are are listed with their
tests, so that a user sees when a proof rests on one
({ref "limits-known-gaps-pinned-by-tests"}[Limits]). Known wrong answers of this release give a
defined result, a value or a run where the right answer is UB, another value, `unsupported` or a
refusal, so a proof that a run meeting the case is safe, or that its result or output has a
property, can be false; some also give UB, or an outcome Linux never gives, where the program is
defined, so a bug claim or a refinement can be false. Limits lists the cases known at this release
({ref "limits-known-wrong-answers"}[Known wrong answers]).

When one step both commits UB that the standard decides and reaches a case the semantics does not
model, it reports the UB, since answering `unsupported` first would turn a real bug into no claim.
The few exceptions are listed with the rule
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]).

## How each construct is classified
%%%
tag := "coverage-how-each-construct-is-classified"
%%%

The table shows each construct's status; the reason is in the section its last column links. A
modelled construct rests on one of three grounds: the text alone; a reading, the meaning chosen
where the text leaves a case open ({ref "readings"}[Readings of LangRef]); or a named assumption, a
fact outside the module that the semantics fixes, such as the C library being the one linked, which
the interpreter's `--assumptions` report lists
({ref "limits-assumptions-about-the-environment"}[Limits]). A refused or `unsupported` construct is
outside the fragment or a boundary (next section). No construct gets a guessed meaning.

One row may hold several statuses, which its cases separate by site, mode or operand. `convergent`
is dropped on a definition, whose body the semantics sees, and refused on a declaration, whose body
it cannot see, and on a call site; in the GPU mode it is modelled on a definition and on a call to a
definition or a GPU intrinsic. `fcmp` is modelled, but refused with the fast-math flag `fast` or
`reassoc`.

Intrinsics, aliases and ifuncs are refused where they are used: an intrinsic outside the fragment
may be declared if nothing uses it. Other refusals, such as a `thread_local` global's, hold for the
whole module. In an unreachable basic block, which no run reaches, a refused instruction is skipped
but still checked for invalid IR ({ref "front-end-unreachable-blocks"}[Unreachable blocks]); a call
there of an undeclared `llvm.*` name the front end cannot classify
({name LLVM2Lean.Frontend.Elab.undeclaredUnknown}`undeclaredUnknown`) refuses the module, since
LLVM may hold the name invalid.

## Where the semantics answers `unsupported`
%%%
tag := "coverage-where-the-semantics-answers-unsupported"
%%%

Two kinds of case end in a refusal or in `unsupported`. Some are outside the fragment: the semantics
does not model them, as with vector atomics or `va_arg`. The others are _boundaries_, cases on which
the semantics cannot be exact: LangRef gives a guarantee no consequence and LLVM does not act on it,
the readings of the text disagree and LLVM's code settles neither, as where its passes take both,
or the model cannot hold what the text keeps.

The front end refuses most cases that a module's text shows. A case that depends on a value or an
address is left to the run, as is a `*` width in a `printf` format, which is data, and so are a few
that the text shows, such as calls of `llvm.returnaddress`. A run that reaches such a case ends in
{name LLVM2Lean.IR.Outcome.unsupported}`unsupported`, with a message naming it.

A boundary may also lie in a claim: the safety claim of threaded runs,
{name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads`, holds of no module that owes progress
(`mustprogress`, `willreturn`), since it judges no run that never ends
({ref "memory-model-safety-of-a-threaded-run"}[The memory model]).

Tests fail when such a case gains a meaning. In a pair of small modules, one must end in
`unsupported` and a near variant must return a known value, which keeps the boundary narrow
(`LLVM2Lean.Tests.IR.Sem.Pairs`); valid IR that the front end must refuse stands beside nearby IR
that it keeps (`LLVM2Lean.Tests.Frontend.Elab.Exact`); unit tests check others.

Some `unsupported` answers name no construct, and have no row: the interpreter's caps on the work
of one step ({name LLVM2Lean.IR.SemCfg.bulkLimit}`SemCfg.bulkLimit`), which the default
configuration, `SemCfg.exact`, leaves off
({ref "fidelity-executable-runs-and-their-speed"}[Fidelity]), and bounds of the model's encodings,
such as a `pthread_t` that must fit in 64 bits
({ref "limits-what-the-semantics-does-not-model"}[Limits]).

# How the table is made
%%%
tag := "coverage-how-the-table-is-made"
%%%

A table written by hand goes stale with the first refusal added to the code, so a script,
`llvm2lean/scripts/coverage.py`, reads this one off the code: its tables of the intrinsics,
attributes, opcodes, linkages, metadata kinds and library functions it accepts or drops, the front
end's refusal messages, and the semantics' `unsupported` messages, written where it answers or in a
reason function (`…Why`, `…Msg`, `…Refusal?`). A message built otherwise, as for a failed
`pthread_create`, is not read: the table lacks its case. A file beside it,
`llvm2lean/scripts/coverage/sites.tsv`, places these messages under headings of LangRef, the limits
apart, and so leads from a message to its row.

The script's check, `coverage.py --check`, fails when the table differs from the code or the code
gains a message that no one has placed; placings go by declaration and message, not by line, so
that an edit elsewhere leaves them current. The untestable marks come from the corpus's list of
the features LLVM 23.1.6 lacks.

{include 1 LLVM2LeanManual.Semantics.CoverageTable}
