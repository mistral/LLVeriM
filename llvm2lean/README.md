# LLVM2Lean

A formal semantics of LLVM IR in Lean 4, built on FVM, the formal virtual machine in `../fvm/`: the
Lake package `llvm2lean`. It reads a module of textual LLVM IR (`.ll`), elaborates it into Lean, and
gives it the meaning that LLVM's Language Reference gives it, undefined behaviour and poison
included, for sequential and multi-threaded programs and GPU kernels. On that meaning it offers:

- an interpreter, `llvm2lean-run`, which runs a module and reports its outcome: a return value,
  undefined behaviour with the rule that makes it so, or `unsupported` where the semantics cannot be
  exact;
- a program logic and proof kits, to prove properties of a module's functions in Lean, such as the
  absence of undefined behaviour on every input;
- tests, and a validation against LLVM itself: llubi, its reference interpreter that detects
  undefined behaviour (`llvm/tools/llubi`), its verifier, its floating-point arithmetic and its
  optimiser.

For a multi-threaded module this release gives runs and a safety claim, `Module.SafeThreads`, but
no proof reaches its runs: the chain to the claim has open links, and the claim holds of no module
that locks a mutex, carries alias metadata or was compiled from C++ (Limits, "Unproved links for
threaded programs"). No card or corpus file of the validation runs a GPU launch (Limits, "What the
validation does not cover").

The semantics is exact by rule: it reports undefined behaviour where the Language Reference, C17,
C++ or POSIX says so, and where the Language Reference states a guarantee whose breach LLVM 23.1.6's
optimiser acts on; elsewhere it gives the text's meaning exactly. Where the text reads two ways and
no pass acts, llubi's reading settles the case, read from its source and checked by a run; where a
pass and llubi disagree, the pass decides. The semantics answers `unsupported` where LLVM's code
gives no answer or a run cannot tell, and it also refuses some valid programs (docs: limits, "Valid
programs the semantics rejects"). Each reading that LLVM's code settles is a row of a ledger,
`corpus/llvm-readings/README.md`, with what settled it and how to recheck it on a new LLVM release:
a command, or the lines of LLVM's source to read again.

This release falls short of that rule in known cases, which the manual's chapter Limits lists. The
list holds the cases known at this release, not every case:

- a short list of named deviations, each kept for a stated reason, such as `undef` read as poison
  and alignment judged over every placement of a block (docs: readings of LangRef, "Deviations
  that add undefined behaviour");
- 62 known wrong answers that can make a safety proof false (docs: limits, "Known wrong
  answers of this release"): the semantics runs a module, or gives a value or an outcome other than
  undefined behaviour, where the right answer is undefined behaviour, another value, `unsupported`
  or a refusal, such as a CPU-time clock that never goes back where Linux's can, so a proof that a
  run meeting one is safe, or that its result or output has a property, can be false;
- parts of those entries, with about 30 further answers, that err the other way: the semantics
  reports undefined behaviour, or an outcome Linux never gives, where the program is defined, so a
  bug claim, or a refinement whose source run meets one, can be false. The manual names the cases
  of the entries in full and gives examples of the further answers, not a list;
- known gaps, pinned by tests (docs: limits, "Known gaps pinned by tests"): one, an access of no
  byte under `memory(...)`, adds undefined behaviour, so a bug claim there can be false; the others
  give a defined result where LangRef or POSIX gives undefined behaviour or the answer should be
  `unsupported`, alias metadata among them, so in each a proof that a run meeting the case is safe,
  or that its result or output has a property, can be false too.

A theorem's guarantee is about a binary built from the verified text, the module's text without its
alias metadata, unless the theorem states the alias judgement: by `llc`, or by a `clang` that cannot
fuse floating-point operations into results the semantics does not give, and is given the target
and the two options that `LLVM2Lean.Frontend.buildRecipe` lists (`llvm2lean-run --emit-verified`
prints them) (docs: limits, "The trusted base"; reading a module, "The verified text").

FVM, beside this folder, gives it loops, calls, memory, threads and their theorems; the semantics
supplies LLVM's types, values, instructions and memory.

## Contents

| path | what it holds |
|---|---|
| `LLVM2Lean/IR/`, `LLVM2Lean/Frontend/` | the semantics and the front end that reads `.ll` files |
| `LLVM2Lean/ProofKit/`, `LLVM2Lean/Kit/` | the proof kits: tactics and lemmas for proofs about modules |
| `LLVM2Lean/Tests/` | the tests, and proofs of benchmark programs and case studies |
| `LLVM2Lean/Validations/` | the value tables checked against llubi and LLVM's `APFloat` |
| `corpus/`, `bench/` | the differential test's corpus with llubi's recorded results, the negative corpus, the ledger of LLVM's readings with their cases (`corpus/llvm-readings/`), and the benchmark programs and validation cards |
| `docs/` | the manual, a Verso book: a first proof, the semantics in LangRef's order, its validation, proofs and limits; `docs/README.md` builds it |
| `scripts/` | the gate and its checks, the property-based tests (`scripts/pbt/`, a package of its own), and the experiments against LLVM |

`CONTRIBUTING.md` describes the layout in full and the rules of a change.

## Using LLVM2Lean

### Running a module

`lake exe llvm2lean-run FILE.ll...` runs the `main` of each file and prints one JSON record per
file; the first run builds the interpreter. Three files of the differential test's corpus, whose
`main` returns `40 + 2`, divides by `1 - 1`, and calls the C library's `rand`:

```sh
lake exe llvm2lean-run corpus/stage0/fidelity/ret.ll corpus/stage0/fidelity/divzero.ll \
  corpus/stage0/fidelity/extcall.ll
```

```json
{"file": "corpus/stage0/fidelity/ret.ll", "mode": "det", "verdict": "ret", "value": 42, "stdout": "", "ub_message": null, "stderr": "", "outputs": {}, "inputs_used": {}, "signal": null, "detail": null, "stage": "run", "internal_choices": 0, "alloc_choices": 0, "layout_choices": 4, "alias": {"judged": 0, "verdict": "none", "first": null, "ub": null, "pending": [], "pending_count": 0, "violations": 0, "complete": true}}
{"file": "corpus/stage0/fidelity/divzero.ll", "mode": "det", "verdict": "ub", "value": null, "stdout": "", "ub_message": "sdiv: divisor may be zero, or INT_MIN / -1", "stderr": "", "outputs": {}, "inputs_used": {}, "signal": null, "detail": null, "stage": "run", "internal_choices": 0, "alloc_choices": 0, "layout_choices": 4, "alias": {"judged": 0, "verdict": "none", "first": null, "ub": null, "pending": [], "pending_count": 0, "violations": 0, "complete": true}}
{"file": "corpus/stage0/fidelity/extcall.ll", "mode": "det", "verdict": "unsupported", "value": null, "stdout": "", "ub_message": null, "stderr": "", "outputs": {}, "inputs_used": {}, "signal": null, "detail": "call to @rand: a standard-library function without built-in semantics (its contract is the standard's)", "stage": "run", "internal_choices": 0, "alloc_choices": 0, "layout_choices": 5, "alias": {"judged": 0, "verdict": "none", "first": null, "ub": null, "pending": [], "pending_count": 0, "violations": 0, "complete": true}}
```

The record's `verdict` is the outcome of the run:

- `ret`: the program ended, by `main`'s return or by `exit`, and `value` is its exit status: the
  low 8 bits of the result, `"poison"`, or `"abort"` for a trap; `stdout` is what it printed.
- `ub`: the run reached undefined behaviour, and `ub_message` names the rule it broke, here
  `sdiv`'s, whose divisor is zero.
- `unsupported`: the semantics cannot answer exactly, and makes no claim; `detail` says why, here
  a library function without a semantics, and `stage` whether the front end refused the module
  (`parse`, `elab`, `wf`) or the run reached the construct (`run`).
- `timeout`: the run stopped at a limit, its fuel or memory, and says nothing about the program;
  `crash` is an error of the interpreter, and `cut` a run that breaks a named assumption about the
  environment, so is not one of the program's runs.

The options a first run needs:

- `--fuel N`: the machine steps before a `timeout` (10,000,000 by default).
- `--oracle-seed N`: a run answers each choice the semantics leaves open, such as the value of a
  `freeze` of poison, with zero (mode `det`); this option answers with seed `N`'s values instead.
  `--outcomes K` lists the distinct outcomes of zero and seeds `1` to `K`: a sample, not every
  behaviour.
- `--assumptions FILE...`: no run, but a report per file of what a proof about it takes from
  outside the module, such as the target, the library functions it declares and a stack that
  never runs out.

`lake exe llvm2lean-run --help` lists every option; `scripts/difftest/README.md` describes the
record's fields, and the header of `Interp.lean` the modes.

### Proving a property

`ll_def name "…"` brings the text of a module into Lean: the front end reads and checks it when
the file elaborates, and `name : IR.Module` is the module it produced, the one the interpreter
runs, with its defined functions `name.f0`, `name.f1`, … in the text's order. The text states its
target, an x86-64 Linux `target datalayout` and `target triple`, since a theorem is about the
program that LLVM compiles. `LLVM2Lean/Tests/IR/Own/SafeDiv.lean` proves that a function whose
`udiv` would be undefined behaviour on a zero divisor has none, on any input:

```lean
ll_def divMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @safe_div(i32 noundef %n, i32 noundef %d) {
entry:
  %z = icmp eq i32 %d, 0
  %e = select i1 %z, i32 1, i32 %d
  %q = udiv i32 %n, %e
  ret i32 %q
}
"
```

Its contract is a triple about its call. The statement names the call's arguments and the result:

```lean
/-- The arguments of a call of `safe_div`. -/
def args (n d : BitVec 32) : List Val := [.int 32 (.val n), .int 32 (.val d)]

/-- What `safe_div` computes: `n / d`, or `n` when `d` is zero. -/
def quot (n d : BitVec 32) : BitVec 32 := if d = 0 then n else n / d

#guard quot 7 2 == 3 && quot 7 0 == 7

/-- The result `quot n d`, the caller's state kept. -/
abbrev Post (n d : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (quot n d))) ∧ St.Kept s₀ s
```

```lean
theorem safe_div_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some divMod.f0)
    (n d : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args n d, tys, {}⟩
    ⦃Post n d s₀; ET⦄ := by
  llvm_from_native (call mdl g hg n d tys s₀)
```

In any module whose function `g` is `safe_div`, for every `n` and `d`, from a caller state where
`safe_div` is not active and the memory is well formed, the call returns `quot n d` and keeps the
caller's state (`St.Kept`); `ET` excludes every other outcome: no undefined behaviour, no
`unsupported`, no divergence. The file proves it in three steps, a theorem each: `body` walks the
function's one block with `llvm_bwalk`, which leaves two goals, the `udiv`'s undefined behaviour,
refuted since the divisor is `1` when `d` is zero, and the result; `call` enters the call;
`safe_div_spec` reads it back over the whole state with `llvm_from_native`. A proof about another
function of one block starts from a copy of the file.

For one run on given inputs, `llvm_eval` of `LLVMKit` proves a claim by evaluation in the kernel,
in one line: `LLVM2Lean/Tests/CaseStudies/Ported/F1/AbsInt.lean` runs an input to undefined
behaviour from the state module initialisation builds; the theorem it states from that run is
weaker, that the call is not safe from every state with nothing active, and does not record the
run. Proofs of loops, memory and calls are in the case studies,
`LLVM2Lean/Tests/CaseStudies/` (Euclid's loop: `Ported/Pilot/Gcd.lean`), and in the proofs of the
benchmark programs, `LLVM2Lean/Tests/Bench/`.

### Requiring it from another project

A project requires the package from Git, with `subDir = "llvm2lean"`, at a release tag
`llvm2lean-v<version>` (`../README.md`, "Requiring a package"):

```toml
[[require]]
name = "llvm2lean"
git = "https://github.com/mistral/LLVeriM.git"
rev = "llvm2lean-v0.4.1"
subDir = "llvm2lean"
```

A project that requires it names the same Lean in its own `lean-toolchain`,
`leanprover/lean4:v4.35.0`.

The package requires FVM at the release `fvm-v0.6.0`, and a project that also requires FVM
requires that release. Its modules then import the libraries they use:

- `import LLVM2Lean`: the semantics, the front end with `ll_def`, and the program logic;
- `import LLVM2Lean.Kit`: the LLVM proof kit, `LLVMKit`, with `llvm_eval`;
- `import LLVM2Lean.ProofKit`: its generic half, `ProofKit`.

## Building and checking

```sh
lake build                  # the libraries, their tests and validations (about 50 minutes on 4 CPUs)
lake test                   # the recorded checks against llubi and the negative corpus
sh scripts/check.sh --build # the gate: a line per stage (--half adds a heartbeat stage, AGENTS.md)
lake exe llvm2lean-run --help
```

The full build needs a machine with at least 16 GiB of memory; set `LEAN_NUM_THREADS` to its CPUs.
The gate also needs Python 3.11 or later, as `python3`.
`AGENTS.md` lists each check with the CPUs, memory and time it takes, the validation and how to
rerun it, the pinned Language Reference, the known limits, and how to move to a newer FVM.

## Third-party material

LLVM2Lean's code and text are under the repository's licence, Apache-2.0 (`../LICENSE`). Material
from other projects keeps its licence: `THIRD-PARTY.md` lists it (from the LLVM Project, TinyGo,
musl, the GNU C Library, whose error messages are under LGPL-2.1-or-later, and the open-source
projects of the benchmark programs), with the licence texts in `LICENSES/`, in LLVM's corpus folders
and in the list itself.
