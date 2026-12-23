import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Fidelity" =>
%%%
tag := "fidelity"
%%%

Every proof in this manual is about LLVM2Lean's definition of LLVM IR, and no proof can say
whether that definition is LLVM's: a wrong rule makes every proof that uses it a proof about
another language, and each proof still checks. This chapter is about the question the proofs leave
open, how far the semantics agrees with LLVM, a link of the trusted base that is validated, not
proved ({ref "limits-the-trusted-base"}[The trusted base]).

LLVM has no formal definition to compare with: its Language Reference is prose, and what LLVM does
is what its tools do. The evidence is agreement with independent implementations of LLVM, namely
llubi, LLVM's interpreter that detects undefined behaviour, its verifier, `APFloat`, the
floating-point arithmetic of its constant folder, its optimiser and native runs; and with
behaviours and models written from LangRef, C17 and POSIX.

The comparison rests on one fact: the semantics runs, so a test of the package's interpreter is a
test of the semantics. LLVM's tools run in experiments, and their answers are committed beside the
package, so that its checks need no LLVM: `lake build` elaborates the library, its tests and the
value tables; `lake test` runs the differential test and the negative corpus; the _gate_, the script
`scripts/check.sh`, runs those two among other stages, and with `--build` also the build and the
property tests.

Errors weigh differently by direction. An undefined behaviour or an outcome of LLVM's that the
semantics misses can make a proof call safe a program that LLVM compiles into something else; one
the semantics adds, UB or a less defined value such as poison, makes a safety proof harder, never
false, where the operations respect the order of values
({ref "types-and-values-refinement-of-values"}[Refinement of values]), but it can make a refinement
false ({ref "limits"}[Limits]). So the comparisons with llubi are one-sided, llubi's outcome having
to be one of the semantics', and a missed undefined behaviour is the gravest failure; where both
sides are deterministic, as in the value tables, the match is exact.

FVM, the formal virtual machine the semantics is built on ({ref "fvm" (remote := "fvm")}[FVM]),
calls _validations_ the checks that read another implementation's answers
({ref "maintaining-tests-and-validation" (remote := "fvm")}[FVM's manual, "Tests and validation"]).
The cards and the property tests are checks of another kind, written from the text of LangRef, C17
or POSIX: separate from the semantics' code, but blind to a misreading that both share. The table
gives each result at this revision with the file that holds it; a validation marked _recorded_ ran
once and goes stale when the semantics changes.

:::table +header
*
  * validation
  * compared with
  * rerun on every change
  * result (file)
*
  * {ref "fidelity-the-differential-test"}[The differential test]
  * llubi, on 545 programs
  * the gate, `lake test`
  * 584 judged llubi runs: 352 agree, 33 allowlisted, 128 skipped for our `unsupported`, 59 for
    llubi's gaps, 12 inconclusive, none failing (`corpus/expectations/expectations.tsv`)
*
  * {ref "fidelity-the-value-tables"}[The value tables]
  * llubi; `APFloat`
  * `lake build`
  * 19,024 integer and 9,639 floating-point rows, each checked by the build
    (`LLVM2Lean/Validations/Value/`)
*
  * {ref "fidelity-the-negative-corpus"}[The negative corpus]
  * LLVM's parser and verifier
  * the gate, `lake test`
  * 493 invalid inputs, 100 of them accepted with a reviewed reason (`corpus/neg/manifest.tsv`,
    `corpus/neg/known.tsv`)
*
  * {ref "fidelity-llvms-readings"}[LLVM's readings]
  * LLVM's optimiser and llubi, against themselves
  * `scripts/llvm/recheck-readings.sh`, at each LLVM release; the gate tests the script
  * 80 readings in the ledger and 31 C-library readings in a second table, from 98 cases and 4
    C-library probes (`corpus/llvm-readings/README.md`)
*
  * {ref "fidelity-the-validation-cards"}[The validation cards]
  * behaviours written first; llubi, native runs, sanitizers, model checkers
  * recorded
  * 208 cards: 89 agree, 115 record a mismatch, 108 of them with an `unsupported` of the
    interpreter, 78 of those on threaded modules with alias metadata, 4 incomplete
    (`bench/cases/*/summary.tsv`, `bench/cases/*/ll/`)
*
  * {ref "fidelity-litmus-suites-and-threaded-c-programs"}[Litmus suites]
  * FVM's memory models
  * recorded
  * 1,126 tests agree at `-O0` and `-O2`, the 41 racy ones under the race rule too
    (`LLVM2Lean/Tests/IR/Concurrency/litmus/results.tsv`, `rule-results.tsv`)
*
  * {ref "fidelity-the-property-tests"}[The property tests]
  * models written from LangRef and C17
  * the gate, with `--build`
  * none committed
:::

A first run of the interpreter is in {ref "how-to-verify-running-it"}[How to verify a program];
what no validation gives is gathered in
{ref "limits-what-the-validation-does-not-cover"}[Limits].

# The interpreter
%%%
tag := "fidelity-the-interpreter"
%%%

The interpreter, `llvm2lean-run`, is the semantics run, not a second implementation of LLVM, so a
disagreement on its side is the semantics' or the front end's.

For each file it parses the module, elaborates it into the semantics' syntax, checks it with the
checker {name LLVM2Lean.IR.Module.wf}`Module.wf`, the static check that it is well formed, and runs
the machine from `main` at a fixed _oracle_, the source of the run's choices
({ref "semantics-oracles"}[Oracles]). It prints one report: a verdict, the value, the standard
output, an error message and the `stage` that produced it (`parse`, `elab`, `wf` or `run`).

Each verdict but the last says how the run ended, by a return or an outcome of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes], or that the front end refused the module:

-  `ret`: `main` returned, the run called `exit`, or it trapped (`abort`, `llvm.trap`, an exception
  out of `main`), with value `abort`;
-  `ub`: undefined behaviour (UB), which LangRef gives no meaning
  ({ref "semantics-undefined-behaviour-is-an-outcome"}[Semantics]);
-  `unsupported`: at `parse`, `elab` or `wf`, the front end _refused_ the module, and the stage says
  where, not why; at `run`, the run reached what is `unsupported` and ended in that outcome, about
  which the semantics claims nothing, or a judgement beside the run could not decide: the
  `mustprogress` detector, the alias judgement or `--race-rule` (below);
-  `timeout`: the run used up its _fuel_, the steps it may take, its addresses or its stack budget,
  or deadlocked;
-  `cut`: the run broke the one _named assumption_, a fact about the environment that proofs take
  as given, that the semantics watches: callbacks stay within the call's attributes
  ({ref "limits-assumptions-about-the-environment"}[Limits]);
-  `launch-failure`: under `--launch`, a configuration outside PTX's limits or the kernel's
  `reqntid` or `maxntid`, with the reason in `detail`: neither a return nor UB;
-  `crash`: a dynamic check the checker should have ruled out failed, or a step did not finish: a
  bug;
-  `resource`: the runner's, for a process killed by its cap on time or memory.

When the fuel runs out, the `mustprogress` detector looks for a cycle without the progress LangRef
requires, and reports one as `ub`, a verdict proved to be a violation of the run, or as
`unsupported` where the readings of `mustprogress` differ
({ref "progress-the-detector"}[The detector]).

The default run also _judges the alias metadata_, the module's claims that two accesses do not
alias, and checks `noalias` as the semantics does
({ref "metadata-the-interpreters-alias-verdicts"}[Metadata]). The option
`--relaxed`, the relaxed configuration
({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]), also drops
the metadata unjudged, so that a module that declares a thread-library function and has alias
metadata, which the default run answers `unsupported` for, can still be compared
({ref "fidelity-litmus-suites-and-threaded-c-programs"}[Threaded C programs]).

## Executable runs and their speed
%%%
tag := "fidelity-executable-runs-and-their-speed"
%%%

The differential test runs each file four times a side, at up to ten million steps a run. The big
step {name LLVM2Lean.IR.Module.call}`Module.call`, the meaning of a call that proofs use, cannot run
that long: it is a least fixpoint whose unfolding is not tail-recursive. `llvm2lean-run` is a
compiled executable that runs the machine's step, the same definition, in FVM's fuelled,
tail-recursive loop: the _executable run_, {name LLVM2Lean.IR.Exec.run}`Exec.run`
({ref "semantics-the-executable-run"}[The executable run]; FVM's
{ref "trace-layer-an-executable-driver" (remote := "fvm")}[executable driver]). A run that
finishes within its fuel is the semantics' run at the same oracle, standard output included
({name LLVM2Lean.IR.Exec.run_done}`Exec.run_done`).

The configuration is not quite the definition's: the interpreter adds two caps. A cap on the live
heap, set by `--max-mem`, makes an allocation over it fail; the differential test gives both
interpreters the cap it gives llubi, 256 MiB. A cap on the work of one step whose size the program
supplies, such as a `memset`'s length, makes a larger step `unsupported`; `memcpy`, `memmove`,
`memset`, `realloc` and `printf` judge their own undefined behaviour first
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]), `printf` by
treating a conversion whose field width or precision is over the cap as one it does not run
({ref "library-printf"}[`printf`]). Each cap either
_selects_ a behaviour the semantics allows, since any allocation may fail, or _removes_ one, since
`unsupported` claims nothing; neither adds a behaviour. That is
argued, not proved: the property test named `caps` checks it on random programs
({ref "fidelity-the-property-tests"}[The property tests]).

## Seeded runs of the interpreter
%%%
tag := "fidelity-seeded-runs-of-the-interpreter"
%%%

Every mode runs at an oracle fixed before the run starts, so a finished run in any mode is the
semantics' run at that oracle. The modes only choose which oracles to sample:

- `det`, the default: the zero oracle, the first choice everywhere, as llubi's `--deterministic`;
- `--oracle-seed N`: a pseudo-random 64-bit answer at each position; `--outcomes K`: the distinct
  outcomes of `det` and of the seeds `1` to `K`;
- `--fail-seed N`: about one choice in sixteen takes its exceptional branch, such as a failed
  allocation, a spurious wake-up or a failed weak `cmpxchg`;
- `--layout-seed N`: blocks at pseudo-random addresses;
- `--oracle-list` and `--env-list`: a _replay_ of given answers; `--sched-seed N` and
  `--env-seed N`: drawn schedules of the threads and answers to external calls.

A seed keeps allocation and layout as `det` has them, because seeded runs are compared with llubi's,
whose allocations never fail. Suppose llubi reports a UB that the semantics misses. If the seed
also failed a `malloc`, the semantics' run would end in a UB of its own, a null dereference, and
the verdict table, which asks only that some outcome be UB, would read the pair as agreement,
hiding the miss.

So under a seed an allocation fails only at the answer `1`, one value in 2^64, and an answer places
a block only when it is an admissible address, less than 2^47, which happens with probability about
2^-17. The chances are not zero because a seeded run stays the semantics' run at an oracle, where
any allocation may fail. Failures and layouts are explored by `--fail-seed` and `--layout-seed`,
which the cards judge, never against llubi.

That a replay reproduces the run whose answers it reads is checked, not proved: FVM proves one
machine step at the answers it read to be that step again
({ref "effects-layer-reading-the-oracles-only-at-the-counters" (remote := "fvm")}[FVM's oracle
counters]), but the induction over a whole run is not written.

## Verdicts of runners and facades
%%%
tag := "fidelity-verdicts-of-runners-and-facades"
%%%

A _runner_ is a tool around the semantics, such as the interpreter's pool of threads; a _facade_
is a judgement defined over the semantics for proofs. Three of their answers differ from the
semantics' own, and none is its claim:

- Looser: the report on a module that declares a thread-library function, or on a GPU kernel's
  launch, is a run under sequential
  consistency (SC), one interleaving of the threads' accesses, with no race rule. A racing read
  gets the interleaving's value, where LangRef gives `undef` and the semantics reads poison
  ({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison];
  {ref "readings-undef-read-as-poison"}[`undef` read as poison]).
- Looser: `--races` lists the racing pairs of accesses in the schedules run, and `--race-rule`
  reruns a schedule with its racing reads poisoned. Both are samples (`races_complete: false`), and
  no theorem ties the second to the semantics' model of concurrent runs
  ({ref "memory-model-sampling-runs-under-the-race-rule"}[Sampling runs under the race rule]).
- Stricter: {name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads`, the safety claim of a
  threaded run, is false of many modules by construction, among them every one with alias metadata
  or a function that owes progress
  ({ref "limits-unproved-links-for-threaded-programs"}[Limits]). Its falsity there says nothing
  about the module.

Otherwise a threaded `ret` would read as LangRef's answer, and a race not found as a proof that
none exists
({ref "bindings-what-is-only-tested" (remote := "fvm")}[What FVM only tests]).

# The differential test
%%%
tag := "fidelity-the-differential-test"
%%%

The differential test is the main validation. One corpus is run by llubi and by the interpreter,
each file deterministically and under three seeds a side; each llubi run is judged against the
interpreter's by a fixed table with a reviewed list of exceptions; and the verdicts are compared
with stored ones. The gate runs it on the corpus stages S0 to S2, 545 files, and so does
`lake test`. Its steps are scripts under `scripts/difftest/`; llubi's side is recorded
({ref "fidelity-recorded-results"}[Recorded results]).

## `llubi` as the reference oracle
%%%
tag := "fidelity-llubi-as-the-reference-oracle"
%%%

llubi is part of LLVM's own sources (`llvm/tools/llubi`). It reports a UB at the instruction that
commits it and resolves its choices deterministically or by a seed; native runs, the other
independent executable, cannot see a UB. llubi has a second role: where LangRef reads two ways and
no pass of LLVM's optimiser acts, its reading, read from its source and checked by running it,
settles the case ({ref "readings-how-a-reading-is-chosen"}[Readings, "How a reading is chosen"]). In
this manual _the reference_ means llubi, or `APFloat` in the value tables, an oracle in the testing
sense, not FVM's. Five traits shape the protocol:

- under `--deterministic`, it makes fixed choices
  ({ref "fidelity-deterministic-and-seeded-oracle-runs"}[Deterministic and seeded oracle runs]);
- it fuses `llvm.fmuladd` unless told not to;
- its exit status is ambiguous (1 may be a UB, a poison return or an unknown call), so its
  standard error is read instead;
- its C library is small (the `malloc` family, `new` and `delete`, `puts`, `printf`, `exit`,
  `abort`), and it reports a valid `printf` precision as UB, read as `unsupported`;
- it runs no `va_start`, unwinds no exception, runs no `llvm.global_ctors`, and detects no
  non-termination.

Some rules are outside llubi's sight: attributes such as `returned` and `nofree`, and the duty of
progress ({ref "limits-what-llubi-does-not-check"}[Limits]). There the
differential test would pass whatever the semantics did, so each is pinned by a _UB/control pair_
of programs in `LLVM2Lean/Tests/IR/Sem/Pairs/`.

For `returned`, a parameter's promise that the function returns it, the UB program passes 3 to a
function that returns 5: its run must be UB, with a message naming `returned`. The control returns
its argument, and its run must return 3. A change that drops the check agrees with llubi as well as
before, and only the UB side fails; the control fails if the check fires where it must not. Pairs
also pin the _named deviations_, the rules under which the semantics departs from LLVM's code
({ref "readings-deviations-that-add-undefined-behaviour"}[Readings]), and its `unsupported`
boundaries.

## A `main` that exposes poison
%%%
tag := "fidelity-a-main-that-exposes-poison"
%%%

Without its trace, llubi reports a poison value only when `main` returns one. To observe a
function `FUNC`, the script `harness.py` wraps it in a `main` that prints the frozen result and
returns `trunc(xor r, r)`, zero when `r` is a value and poison exactly when `r` is:

```
define i32 @main() {
  %r = call iN @FUNC(iN ARG, ...)
  %f = freeze iN %r
  ; printf("%lld\n", sext(%f))
  %z = xor iN %r, %r
  ret i32 trunc/zext(%z)        ; poison exactly when %r is
}
```

It avoids the two other ways to see poison: llubi's trace of every instruction, about 500 times
slower, and passing `r` to `printf`, which is UB in llubi. The validation cards whose programs
take their inputs as a function's arguments use this wrapper.

## Deterministic and seeded oracle runs
%%%
tag := "fidelity-deterministic-and-seeded-oracle-runs"
%%%

llubi runs each file once with `--deterministic --fuse-fmuladd=false`, then under each of three
seeds. The zero oracle makes llubi's deterministic choices where both allow several: `freeze` of
poison gives 0, a NaN is the positive preferred one, and, with the second option, `llvm.fmuladd` is
not fused, the semantics' first result ({ref "floating-point-contractions"}[Contractions]). Two
choices still differ systematically: uninitialised memory and `undef`, which llubi reads as 0 (a
branch on `undef` takes its false edge) and the semantics as poison
({ref "readings-undef-read-as-poison"}[`undef` read as poison]), go to allowlist rule 1, and the
layout, since llubi's allocator and the zero oracle place blocks differently, to rule 3. Otherwise a
`det` pair is judged on its own: no seeded run can rescue it.

A seeded llubi run is never replayed, since the interpreter's seeds are not llubi's generator; an
outcome equal to llubi's deterministic one adds nothing. Any other is judged against the semantics'
_behaviour set_, the outcomes of the interpreter's runs of the file. A miss fails only when those
runs are evidence against the outcome: `seed-critical`, when llubi has UB the set lacks, or a poison
return where the set has neither UB nor poison, needs a seeded run of ours, an `outcomes` list or a
`det` run that made no value choice; `seed-unmatched`, when llubi's value is missing, needs a `det`
run that made no value choice or a complete `outcomes` list, since a sample rarely holds one value
of many. Without such evidence the pair is `inconclusive`.

Such a gap, a sample missing an allowed outcome, is triaged by enumerating outcomes, by more seeds
or by a reviewed rule, never by narrowing the semantics: a semantics narrowed to pass would allow
fewer behaviours than LLVM, an error no proof detects.

## The verdict table
%%%
tag := "fidelity-the-verdict-table"
%%%

`compare.py` judges each llubi result against the interpreter's reports by a table whose first
matching row decides. "Has `ret v`" means that some outcome of the interpreter returns the same
value with the same standard output.

:::table +header
*
  * llubi
  * ours
  * verdict
*
  * any
  * `crash`
  * `bug`
*
  * past its verifier
  * refused at `wf`, or at `elab` for another reason than a construct outside the fragment
  * `rejected-valid`
*
  * uses a feature LLVM's release lacks
  * any
  * `untestable`
*
  * `unsupported` or `crash`
  * any
  * `skip-oracle`
*
  * any
  * `unsupported`
  * `skip-ours`
*
  * any
  * `cut` or `launch-failure`
  * `skip-ours`
*
  * any
  * `resource`
  * `resource`
*
  * `timeout`
  * any
  * `inconclusive`
*
  * any
  * `timeout`
  * `inconclusive`
*
  * `ub`
  * some outcome `ub`
  * `agree`
*
  * `ub`
  * no outcome `ub`
  * `critical`, or `allowlisted` (rule 8)
*
  * `ret v`
  * has `ret v`
  * `agree`
*
  * `ret v`, `v` not poison
  * only UB or poison
  * `bug`, or `allowlisted`
*
  * `ret poison`
  * neither UB nor poison
  * `critical`
*
  * `ret v`
  * `ret w`
  * `bug`, or `allowlisted` (rule 3)
:::

Each row has its reason:

-  A UB the semantics misses is `critical`, and a poison return too, since poison is a deferred UB.
-  `skip-ours` is never a pass, or a semantics that refused everything would pass. A `cut` run is
  not one of the program's runs, and a failed launch ran no thread (the differential test runs no
  launch): neither has an outcome to compare.
-  A timeout says nothing: llubi detects no non-termination, and the interpreter reports as `ub`
  only the silent cycles its `mustprogress` detector finds.
-  `rejected-valid` catches a refusal by the checker or the elaborator of IR that LLVM's verifier
  accepted, which would otherwise hide as lost coverage; a refusal by the parser, which reads a
  subset of the syntax, stays `skip-ours`.

On an agreeing UB pair the two messages are also mapped to coarse kinds, such as division, bounds
or alignment, and a mismatch of kinds is reported without failing.

The failing results are `bug`, `critical` and `rejected-valid` from the table, `seed-critical` and
`seed-unmatched` from seeded pairs, and `ours-crash`, a crash of a seeded run of the interpreter. A
run that compares nothing, or misses a result, fails too
({ref "maintaining-why-the-gates-test-themselves" (remote := "fvm")}[FVM's gates]). Three stored
lines show the table at work:

:::table +header
*
  * file
  * llubi
  * ours
  * verdict
*
  * `stage0/fidelity/divzero.ll`
  * `ub Division by zero.`
  * `ub sdiv: divisor may be zero, or INT_MIN / -1`
  * `agree`
*
  * `stage0/coverage/returned_mismatch.ll`
  * `ret 4`
  * `ub returned: the result is not the argument …`
  * `allowlisted`, rule 9
*
  * `stage0/provenance/prv_rooted_noalias.ll`
  * `ret 31`
  * `unsupported memory access through a pointer without provenance …`
  * `skip-ours`
:::

Notice that the first pair agrees though its messages differ, and that the third is counted, not
passed.

## The reviewed allowlist
%%%
tag := "fidelity-the-reviewed-allowlist"
%%%

Where llubi and the semantics legitimately differ, a reviewed rule of `corpus/allowlist.txt` accepts
the difference; nothing else is accepted. Its seven rules, with 13 entries in four of them, are of
three kinds, and most of their reasons live in {ref "readings"}[Readings], the log of the semantics'
choices where LangRef leaves a case open.

- *llubi does not apply LangRef or C17.* It skips the entry function's own return attributes
  (rule 5, {ref "attributes-where-attributes-are-checked"}[Attributes]) and the C library's
  preconditions (rule 7, {ref "library-built-in-calls-and-their-c-types"}[Library functions]), and
  makes UB a load from a stack object outside its lifetime, which LangRef makes poison (rule 8,
  {ref "memory-lifetime"}[Memory]).
- *The semantics reads more UB, by a reading.* Uninitialised memory and `undef` read as poison
  (rule 1, {ref "readings-uninitialised-memory-reads-as-poison"}[Readings]); a pointer reassembled
  from the bytes of different pointers, or of a pointer and other bytes, is poison (rule 2,
  {ref "readings-no-provenance-from-integers"}[Readings]); and the readings that follow LLVM's
  optimiser (rule 9, {ref "fidelity-llvms-readings"}[LLVM's readings]).
- *Both are right.* A value computed from an address differs under two admissible layouts (rule 3,
  {ref "pointers-admissible-layouts-and-address-reuse"}[Pointers]), when both sides return one.

The reading of alignment over every layout has no rule: an access is UB if some admissible
placement of its block misaligns it, where llubi checks only the address it chose
({ref "readings-alignment-checked-over-every-layout"}[Readings]). No recorded pair differs by it:
on every misaligned access of the corpus both sides have UB, or the semantics answers
`unsupported`.

A rule is kept honest by its narrowness. Each applies to one row of the verdict table, and the
per-file rules of rules 8 and 9 and one of rule 1 are keyed on a message, anchored at both ends, so
that a changed message matches nothing and sends the file back to review: rule 8 on llubi's message,
the others on the semantics'. The other per-file rules, six of rule 1 and the one of rule 3, accept
any message of their file. Unused rules, and allowlisted files that now agree, are reported. A rule
that widened silently would hide a regression behind an old reason.

## Stored expectations and run metrics
%%%
tag := "fidelity-stored-expectations-and-run-metrics"
%%%

Every judged pair's verdict is stored in `corpus/expectations/expectations.tsv`. `expect.py diff`
fails on a new failure, on a _lost_ entry, compared before (`agree` or `allowlisted`) and not now,
on a removed one, and on a _changed_ one: our own outcome changed, or an allowlisted entry now
agrees (`--allow-changed` accepts the changes a pull request intends). The stored state exists
because a run that compares fewer pairs shows no failure: a parser regression, a construct newly
`unsupported` or a slowdown into timeouts turns compared pairs into skips, silently. Only a
verdict stored per entry catches it.

A passing verdict does not show that our own outcome is still the same either: where llubi does
not make a check, dropping ours leaves the pair agreeing. Hence the changed entries. Our own
`timeout`, the fuel or a heap or stack budget that the gate fixes, is deterministic, so a move into
or out of it is a change; a move to or from a `resource` death is not, since the wall clock and the
resident memory depend on the machine.

Each metric printed has one meaning; a share of "covered" runs is left out, since it would count
timeouts and llubi's own gaps as covered.

## The staged corpus
%%%
tag := "fidelity-the-staged-corpus"
%%%

The gate runs three stages of the corpus:

- S0, 173 probes, mostly hand-written: the rules one at a time, regressions of the checker,
  provenance;
- S1, 195 files from llubi's own tests, one per command line of a test, whose expected outcomes
  also check the script that reads llubi's output;
- S2, 177 modules of C and C++ programs, compiled by Clang at `-O0` followed by `mem2reg`, at `-O1`
  and at `-O2`.

S2 keeps three levels because the optimiser may legitimately remove a deliberate UB, or fold it
into another, so the verdicts differ by level.

Wider stages, S3 to S6, run C programs from outside the package through `scripts/corpus/build.py`
and `run.sh`; neither their programs nor their results are in the package. A module that calls a
built-in of the interpreter's that llubi lacks (`memcpy`, `memmove`, `memset`, `strlen`, `putchar`)
gets a _twin_ for llubi, with the library's C definitions linked in: the two run the same program
but for those functions' code. A file using a feature that LangRef has at its pin and LLVM's release
lacks is `untestable` ({ref "limits-features-untestable-on-the-llvm-release"}[Limits]).

## Litmus suites and threaded C programs
%%%
tag := "fidelity-litmus-suites-and-threaded-c-programs"
%%%

llubi runs no thread, so threaded programs are compared with models and native runs. A _litmus test_
is a small program whose accesses across threads probe one rule of a memory model; FVM checks its
memory models on 1,129 C11 litmus tests, its own and those of the tools Dat3M and diy
({ref "graph-models-the-litmus-suite" (remote := "fvm")}[FVM's litmus suite]). All but three become
C programs with POSIX threads, 1,126, compiled at `-O0` and `-O2` and run in the interpreter's pool
under many schedules. Clang's `-O2` files carry type-based alias metadata, so they run with
`--relaxed`, the metadata dropped ({ref "fidelity-the-interpreter"}[The interpreter]).

A test's _SC outcomes_ are the final values its interleavings give, enumerated from the test and
confirmed by FVM's SC model, which judges all 5,405 but one, over its budget. Every sampled
outcome must be one of them, and every one must be sampled: all 1,126 tests agree at both levels.

The 41 racy tests run again under the race rule, in which a racing read reads poison, the semantics'
reading of LangRef's `undef` ({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison];
FVM's {ref "bindings-the-race-rule" (remote := "fvm")}[race rule]). A run must be one the rule
allows: a defined outcome without a racing read, UB where a poisoned read reaches `printf`, a
defined outcome that drops the poison, or, at `-O2`, a defined outcome where Clang removed the
racing access. All agree. At `-O2` Clang speculates a plain load into a race and drops the value
through a `select`: under a rule that made every race UB that program would be UB, so the optimiser
relies on a racing read being defined, as LangRef and the semantics both make it.

The package's own threaded C programs (`scripts/difftest/threads.py`) are judged three ways:
race-free ones against native runs at both levels, racy ones against SC outcomes worked out by
hand, deadlocking ones by a `timeout` with detail `deadlock`. No result of theirs is committed.

# Recorded results
%%%
tag := "fidelity-recorded-results"
%%%

Running LLVM is an experiment, never a step of the gate. `scripts/llvm-release.sh` fetches LLVM's
release, 23.1.6, the official Linux x86-64 build checked against its published SHA-256, and the
scripts under `scripts/llvm/` run llubi, the verifier and Clang with it. The results are committed,
and the gate compares the package with them. llubi's results for S0 to S2 are keyed by each file's
contents, with llubi's version, caps and flags beside them; a corpus file without a result, or with
one made from other contents or flags, fails the gate. Three kinds of change rerun differently:

- a corpus file added or changed reruns llubi on that file;
- a new release of LLVM is to rerun every experiment. Every recorded result is at 23.1.6: llubi's
  results for S0 to S2, the value tables, the negative corpus, LLVM's readings, the untestable
  features, the cards and the litmus runs, with S2's modules, the cards' and the litmus programs'
  compiled by its Clang. The exceptions: the cards' GenMC and Dartagnan runs, whose model checkers
  compile with a Clang of their own; one card's IR, `bench/cases/f9/ll/race_counter.O0nfl.ll`,
  compiled by Clang 23.1.5; f7's model-checker runs, `bench/cases/f7/summary-results-mc.tsv`,
  made with Clang and llubi 23.1.5 and an earlier interpreter; and the notes of some cards, which
  describe earlier runs at 23.1.5;
- a change to the semantics alone reruns no experiment: the gate and `lake build` compare it with
  the recorded results.

A verdict is never re-recorded silently: the stored expectations are rewritten only after every
stage passed, unless forced, and a change that moves one states which and why.

The split has three reasons. The checks must run where no LLVM tool is installed, continuous
integration included. LLVM's answers change between releases, so a comparison must be against one
pinned, recorded answer. And a key on contents makes a stale result fail rather than judge another
program.

# The value tables
%%%
tag := "fidelity-the-value-tables"
%%%

The value tables check one instruction at a time, on constant operands: 19,024 integer cases (binary
operations with their flags, comparisons, conversions, `select`, the integer intrinsics, vector
lanes) and 9,639 floating-point cases in five formats. The tables are generated Lean modules in
which every block of rows is followed by its check, `#guard failures t == []`: the list of rows on
which the semantics disagrees is empty, and `lake build` fails otherwise. Edge values,
`INT_MIN / -1`, a shift by the width, a poison operand, a NaN's payload, are where a rule written by
hand goes wrong. On integer constants the match is exact: the same value, poison and UB.

*Example.* A row gives the operation, its flags, the width, the operands and llubi's answer:
`bin sdiv - 8 -128 -1 ub` says that `sdiv` on `i8` is UB for `-128 / -1`, and
`bin add nsw 8 127 1 P` that `add nsw` gives poison for `127 + 1`. The helper that follows renders
the semantics' step, {name LLVM2Lean.IR.IBinOp.run}`IBinOp.run`, as the table does:

```lean
namespace FidelityChapter
open LLVM2Lean LLVM2Lean.IR

/-- The semantics' answer for one `i8` row, in the table's notation. -/
def row (op : IBinOp) (fl : IFlags) (a b : PVal 8) : String :=
  match (op.run (m := Except Outcome) fl a b) with
  | .ok .poison => "P"
  | .ok (.val x) => toString x.toInt
  | .error (.ub _) => "ub"
  | .error _ => "error"

#guard row .sdiv {} (.val (-128)) (.val (-1)) == "ub"
#guard row .add { nsw := true } (.val 127) (.val 1) == "P"
end FidelityChapter
```

Both rows are in the tables.

Floating point compares sets, since a NaN result may be any member of a set
({ref "floating-point-nans"}[NaNs]). A row records llubi's results, deterministic and under eight
seeds, and `APFloat`'s. The set comes from neither: the generator computes it from LangRef's text
("Behavior of Floating-Point NaN values" and the payload rules of `fptrunc` and `fpext`),
independently of the Lean library, and is itself checked, since every NaN that llubi or `APFloat`
returns must be in it. The semantics' candidates must be exactly that set; their order is a setting
({ref "floating-point-the-configuration"}[The configuration]), and llubi's deterministic NaN must
come first under `preferred`, the default, and `APFloat`'s under `propagate`.

# The negative corpus
%%%
tag := "fidelity-the-negative-corpus"
%%%

IR that LLVM's parser or verifier rejects must be refused too. The negative corpus holds 493 such
inputs: 343 from LLVM's Verifier tests at the pinned release, one per command of a test that
expects `llvm-as` or `opt` to fail; 148 hand-written cases; and two
files of the differential corpus, each rejection confirmed by LLVM's tools. The gate runs the
interpreter on every input and classifies its report:

- refused at `parse`, `elab` or `wf`: agreement;
- refused for a construct outside the fragment the semantics models: agreement, weaker;
- accepted, so that the run started: a finding;
- a crash of the interpreter: a bug;
- a process killed by a cap: reported.

It fails on an accepted or crashing input that the reviewed list `corpus/neg/known.tsv` does not
name with a reason, and reports a listed input whose class changed. The semantics gives meaning to
valid IR only (LangRef `c46feed`, "Well-Formedness"): a proof about a module LLVM rejects is about
no program LLVM compiles.

The reviewed acceptances are mostly malformed metadata and attributes the front end drops without
checking, unused declarations of intrinsics, and properties that matter only to the linker; their
reasons are readings ({ref "readings-invalid-ir-the-front-end-accepts"}[Readings]). Which of the
verifier's rules the front end checks is in
{ref "front-end-verifier-rules-checked-on-the-raw-module"}[The front end].

# LLVM's readings
%%%
tag := "fidelity-llvms-readings"
%%%

Where LangRef reads two ways, LLVM's code settles the reading: a pass of its optimiser where one
acts on it, llubi's reading where none does
({ref "readings-how-a-reading-is-chosen"}[Readings, "How a reading is chosen"]). The _ledger_,
the table of `corpus/llvm-readings/README.md`, records each settled reading in a row: the reading,
the semantics' answer, what settled it (the rule's step, then a pass or llubi at a line of LLVM's
source, or a clause of C17 or POSIX where no LLVM code decides), the cases that show it, the LLVM
release, 23.1.6, and the command that rechecks it. A pass and llubi that disagree are recorded in
the row too, the pass deciding. Eight rows, marked "no pass checked yet" and showing no case, are
readings not yet checked against LLVM's code.

The cases are the evidence: a small module, its output under `opt -O2` and, where one pass acts on
the claim, under that pass, llubi's verdict on each (kept in `corpus/llvm-readings/llubi.tsv`),
and, where noted, a native build. A changed exit status between a program and its optimised form
shows that the optimiser treated the violation as impossible. Where llubi already calls the program
UB, the pass's output shows it instead: SimplifyCFG drops the path of a zero-size access through
null, as it drops a path to UB, while through a freed or far out-of-bounds pointer InstCombine and
`-O2` delete the access as an access of nothing and SimplifyCFG keeps it. An unchanged status, or a
path no pass folds away, marks where LLVM does not rely on the claim, so that llubi's reading
decides where it has one (`c41`-`c43`, `c52`, `c53`).

A move to a new LLVM release rechecks every row: `scripts/llvm/recheck-readings.sh <release>` reruns
`opt` and llubi on each stored case and lists the rows whose output moved. Each flagged row is
decided again by the rule's steps, the semantics changed where a verdict moves, and the row's
release and citations updated; a row whose settlement is a source citation alone is re-read by hand.
The gate runs the script on stub tools only, so that its checks need no LLVM.

In one case a callee called with `tail` loads from its caller's `alloca`, though the `tail` marker
implies that the callee accesses no `alloca` of its caller. LLVM's alias
analysis trusts the claim, and dead store elimination (DSE, the pass that deletes stores no later
load reads) removes the caller's store before the call: llubi's exit status goes from 42 to 0
under `-O2` and under DSE alone, and the native build exits 0 too. So the semantics makes such a
load UB ({ref "readings-tail"}[`tail`]). The other cases stand behind `tail` again,
{ref "readings-noalias"}[`noalias`], {ref "readings-tbaa"}[type-based alias metadata],
{ref "readings-mustprogress"}[`mustprogress`], `allockind`, `returned`, `nofree`, `norecurse`,
`memory(...)`, `initializes`, the environment's rights, calls through a pointer that designates no
function, zero-size accesses, capture, provenance from integers and the alignment
an `llvm.ptrmask` gives. Some stand behind defined answers: equal `llvm.memcpy.inline` ranges, the
signed zeros of `llvm.minnum` and `llvm.maxnum`, `delete` and `realloc` of a pointer whose address
is 0, a load from a returned frame, `getelementptr nusw` past its object, a `norecurse` cycle on no
stack, a revoked copy handed back to an external call, and a function's exit write against its
other parameters' `noalias`.

# The validation cards
%%%
tag := "fidelity-the-validation-cards"
%%%

A _card_ is a small C or C++ program with a file that states, before any run, what the program is
for, its expected behaviour with citations of LangRef at its pin, C17 or POSIX, and which modes and
oracles judge it. The expected behaviour is a set of _entries_, each the behaviour under one
reading of the program:

-  `ir`, required: LangRef's behaviour of the IR, never LLVM2Lean's, so an `unsupported` of the
  interpreter against a defined `ir` is a _hole_, a finding;
-  `c`: the C or C++ abstract machine's, where it differs, which judges the sanitizers and the model
  checkers, never the interpreter;
-  `sc`: for a threaded program, the outcomes of its interleavings without the race rule, which
  judge the plain pool runs.

An entry's verdict `ub` means UB on every execution it covers; a program with UB on some executions
lists its outcomes instead.

A campaign compiled each card at several levels and judged every run against it: the
interpreter's in several modes, and those of llubi, native builds, the sanitizers, and the model
checkers GenMC and Dartagnan. The package holds 208 cards in eleven families, from integers to
races.

The differential test judges the semantics against llubi; a card judges both against LangRef's
stated behaviour, so it catches a semantics and an llubi that agree and are both wrong. It also
covers what llubi cannot run: threads, unknown external functions, failing allocations, layouts.
Writing the expectation first keeps the runs from shaping it.

The runs are recorded, not rerun: each family's `summary.tsv` names the Clang, the llubi and the
interpreter, by its SHA-256, that ran, and f7's model-checker runs are in its
`summary-results-mc.tsv`, made at 23.1.5. The campaign's runner is not published, so only the
maintainers can rerun the cards. `card.py validate` checks the cards themselves, by hand.
Some cards carry proofs and mutants ({ref "examples-a-loop"}[A loop],
{ref "examples-the-bench-proofs-and-the-case-studies"}[The bench proofs and the case studies]).

# The property tests
%%%
tag := "fidelity-the-property-tests"
%%%

Twelve laws are checked on random cases with Plausible, a property-testing library for Lean, in a
separate Lake package, `scripts/pbt/`. The library thus takes no dependency on the test framework,
and the axiom gate, which allows the library only Lean's three standard axioms, never sees a
property test. Eleven
laws fall into three groups:

- the values: a flag that may make a result poison only adds poison, and the docstrings' bit-level
  wording of that rule agrees with the code; the integer operations against a model written from
  LangRef; `freeze`; the integer intrinsics;
- the front end: printing then parsing gives the module back, implicit names are numbered as LLVM
  numbers them, and well-formed modules elaborate and pass the checker;
- the interpreter: generated programs against the integer model, a `freeze` that never returns
  poison, and caps that only select or remove behaviours.

The twelfth checks `printf` against a model of C17's text, and against the host C library out of
band. These laws test what no theorem states: a docstring's rewording of a rule, or a model's
agreement with the code.

Five _canaries_, laws made wrong on purpose, such as a model that loses poison in `x * 0`, are run
by hand with `pbt --canary`, and each must be caught, so that a law that cannot fail is noticed;
the gate runs the laws, not the canaries. A failing case replays alone from its seed and index,
and shrinking keeps the failure's category
({ref "maintaining-why-the-gates-test-themselves" (remote := "fvm")}[FVM's gates]).

# What the validation leaves out
%%%
tag := "fidelity-what-the-validation-leaves-out"
%%%

Every validation here compares, on the programs it is given, the semantics with another
implementation or a model, or, for the readings, LLVM with itself. None proves the semantics
LLVM's, which therefore stays in the trusted base
({ref "limits-the-trusted-base"}[The trusted base]), and each leaves something out:

- the differential test sees only what llubi checks; UB/control pairs pin the rest, check by check;
- threaded runs and the races found are samples of schedules, and no card or corpus file runs a
  GPU launch;
- alias metadata and the duty of progress have no outside check but the cards and LLVM's readings;
- the caps' harmlessness is argued and tested, not proved.

The full list is in {ref "limits-what-the-validation-does-not-cover"}[Limits], and what the
semantics itself leaves out in {ref "limits-what-the-semantics-does-not-model"}[What the semantics
does not model].
