import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Runs and the machine" =>
%%%
tag := "semantics-runs-and-the-machine"
%%%

This chapter says how the part follows LangRef, how a run of a call ends, how undefined behaviour
shows, the machine that runs a call, the oracles, and the interpreter; a function from
`UndefinedBehavior.md` is its running example.

# How this part follows LangRef
%%%
tag := "semantics-how-this-part-follows-langref"
%%%

The part's chapters are LangRef's top-level sections, split by subject where one section covers
several. LangRef's High Level Structure, for instance, holds the structure of a module, the
attributes, the memory and its pointers, the memory model and floating point: each has a chapter
here. A rule lives in the chapter of its subject, even when LangRef states it elsewhere: the
`llvm.va_*` intrinsics are in {ref "calls"}[Calls], with the calls that pass variadic arguments.

Two chapters rest mostly on sources other than LangRef. {ref "threads"}[Threads and GPU launches]
gives threads a meaning, which LangRef's memory model presupposes but never defines, from POSIX
threads and GPU launches; it takes from LangRef the promises of a call that bind the other threads,
and LangRef's Convergence Intrinsics, which the semantics does not model, are filed with it.
{ref "library"}[Library functions] gives a meaning to the C library functions that the semantics
runs itself, such as `malloc` and `printf`, by C17 (ISO/IEC 9899:2018) and POSIX.1-2024. The table
of {ref "semantics"}[The semantics] gives each chapter its LangRef sections.

After this chapter, read {ref "front-end"}[Reading a module]: every other chapter works on the
module that it builds, and the instructions' chapters compute on the values of
{ref "types-and-values"}[Types and values].

# Citing LangRef
%%%
tag := "semantics-citing-langref"
%%%

The manual cites LangRef by section, at the commit `c46feed` of the `main` branch of llvm-project,
as in `LangRef c46feed, "Poison Values"`; `UndefinedBehavior.md` and `Atomics.md` are cited at the
same commit. The code cites the same text by line, `LangRef c46feed:n`, in the docstring of the
definition that implements the rule.

A citation names its version because LangRef changes with every release. The pin is a commit of
`main`, and no release carries its text yet: the reference implementation is LLVM 23.1.6, whose
parser, verifier and llubi, LLVM's UB-aware reference interpreter, the differential test runs; it
reports the features of the pinned text that they lack as untestable ({ref "fidelity"}[Fidelity]),
and {ref "fidelity-recorded-results"}[Recorded results] lists the older releases some experiments
ran. Code transcribed from LLVM's sources cites the tag it was read at: `llvmorg-23.1.3` for the
lexer and the parser ({ref "front-end-from-text-to-a-module"}[From text to a module]),
`llvmorg-23.1.6` for later transcriptions, such as the verifier's checks and the attribute table. On
a move to a newer text, `scripts/langref_recite.py` carries the code's line citations through the
diff, and every rule whose text changed is read again.

# Runs and outcomes
%%%
tag := "semantics-runs-and-outcomes"
%%%

A run of a call returns a value, unwinds, runs forever, or stops at an _outcome_
({ref "glossary-o" (remote := "fvm")}[FVM's glossary]): an end of the whole run, whatever calls are
active, which keeps the state and the trace of that moment. A return, an unwinding and an outcome
are the run's _ends_. LLVM's outcomes are the eight
constructors of {name LLVM2Lean.IR.Outcome}`Outcome`. Each has a _kind_
({name LLVM2Lean.IR.Outcome.kind}`Outcome.kind`), one of FVM's four error kinds, which classify
every outcome ({ref "memory-layer-error-kinds" (remote := "fvm")}[FVM's error kinds]).

:::table +header
*
  * outcome
  * what raises it
  * kind
*
  * `ub why`
  * immediate undefined behaviour; `why` names the rule broken
  * `ub`
*
  * `unsupported what`
  * something the semantics does not model, reached at run time
  * `unsupported`
*
  * `illFormed what`
  * a check at run time that the checker's theorem rules out, under its hypotheses
  * `unsupported`
*
  * `oom`
  * no address for a new memory block; stack exhaustion when no stack budget is set
  * `exhausted`
*
  * `stackOverflow`
  * an `alloca` or a call over the configured stack budget
  * `exhausted`
*
  * `exit code`
  * a call to `exit`, an external call that exits, or the main thread's return in a module that
    spawns ({ref "threads-the-machine-as-a-pool-program"}[the thread tests])
  * `trap`
*
  * `trap`
  * for instance `llvm.trap`, `abort`, or an exception unwinding out of the entry function
  * `trap`
*
  * `cut why`
  * a run that breaks a named assumption about the environment
  * `exhausted`
:::

A safety claim allows the kinds `exhausted` and `trap`, and rules out `ub` and `unsupported`. The
claims refine this in two ways: one under a stack budget rules out `stackOverflow`, and an `exit`
or a trap while a live activation owes `willreturn` is UB
({ref "progress-the-safety-claims"}[Termination and progress, "The safety claims"]).

The kinds `ub` and `unsupported` stay apart because something the semantics does not model,
read as UB, would be a false bug report, and read as an allowed end, a false proof. A program that
is not well formed has no meaning in LangRef, so `illFormed` is `unsupported` too, never `ub`.

The allowed kinds are ends that are not undefined behaviour. Running out of memory is `exhausted`:
otherwise every proof would have to bound memory. An `exit` and a trap are ends the program asks
for or the language defines, of kind `trap`: memory safety allows them, and a claim about a result
may still rule them out ({ref "from-fvm-outcome-kinds"}[What LLVM2Lean takes from FVM]).

The outcome `cut` marks a run that is not one of the program's runs. The environment's own answers
to an external call stay within its declared attributes ("Environment answers and their
positions"). A callback, though, runs the module's code as part of the call, and may do what the
attributes forbid: call the same `norecurse` external again, or free an older memory block during
a `nofree` call. The run then breaks a _named assumption_, that callbacks stay within the call's
attributes ({ref "calls-callbacks-within-the-declared-attributes"}[Calls]), and ends in `cut`,
which every claim sets aside ({ref "limits-assumptions-about-the-environment"}[Limits]).

Unwinding is not an outcome but a result of the call, which the caller may catch
({ref "calls-how-a-frame-ends-return-or-unwind"}[Calls]); only an exception leaving the entry
function, a thread's start function or an exit handler becomes `trap`. Nor is a run that never ends
({ref "trace-layer-three-kinds-of-run" (remote := "fvm")}[FVM's three kinds of run]).

Besides its end, a run has a _trace_, the list of its events ({name LLVM2Lean.IR.Event}`Event`),
which a refinement must preserve ({ref "bases-events-and-the-trace-base" (remote := "fvm")}[FVM's
events]). An event is a return from an external function that may write memory, with its arguments
and result; a `sideeffect`, which `llvm.sideeffect` and every volatile access that runs emit;
`out k bytes`, bytes that a library function or a system call wrote to outside stream `k`, a
channel to the world outside the process; or `inp k bytes`, bytes that the environment supplied to
a read of outside stream `k` ({ref "library-output-as-trace-events"}[Library functions]). A file
descriptor reaches a stream through the OS state: at the start, descriptor `k` leads to stream `k`
({ref "library-the-start"}[The start]).

*How a status reads.* The last section of each chapter of this part and the chapter
{ref "coverage"}[Coverage] give each construct a _status_
({ref "coverage-how-each-construct-is-classified"}[how it is chosen]):

- _modelled_: the semantics gives it its meaning; the modelled constructs are _the fragment_;
- _refused by the front end_: a module that uses it is rejected before it runs;
- _unsupported at run time_: a run that reaches it ends in `unsupported`, about which the
  semantics makes no claim;
- _dropped by the front end_: it is checked, then removed, so no run sees it;
- _not about semantics_: it defines nothing a run could reach, such as LangRef's notation.

_Skipped_ is not a status: it is what the elaborator does with a statement of an unreachable block
that it cannot translate ({ref "front-end-unreachable-blocks"}[Unreachable blocks]).

# Undefined behaviour is an outcome
%%%
tag := "semantics-undefined-behaviour-is-an-outcome"
%%%

`UndefinedBehavior.md` distinguishes two forms of undefined behaviour (UB): _immediate_ UB, such as
a division by zero, and _deferred_ UB, the values `undef` and `poison`. The semantics makes
immediate UB an outcome: the step that commits it calls the function {name LLVM2Lean.IR.ub}`ub`,
which raises `ub why`, with `why` naming the rule. Deferred UB is a value, which instructions
compute with until a use that LangRef makes UB ({ref "types-and-values"}[Types and values]). The UB
that `mustprogress` and `willreturn` define is neither: it is a property of the whole run, one that
never ends or, for `willreturn`, one that ends in `exit` or a trap while the activation that owes
it is live ({ref "progress"}[Termination and progress]).

An outcome stops the run at the step that commits the UB and keeps the state of that moment, rather
than rolling the step back
({ref "effects-layer-why-outcomes-sit-outside-the-state" (remote := "fvm")}[why FVM's outcomes sit
outside the state]): a proof's postcondition excludes it, and a test that reaches it reports the
rule broken.

Where LangRef's text is unclear, the semantics follows one rule: undefined behaviour where LangRef,
C17, C++ or POSIX says so, or where LangRef states a guarantee whose breach LLVM's optimiser acts
on; where no pass acts, llubi's reading; and `unsupported` only where LLVM's code gives no answer
or a run cannot tell ({ref "coverage-exact-or-unsupported"}[Coverage]). The few named deviations
are in {ref "readings-deviations-that-add-undefined-behaviour"}[Readings of LangRef], and the
few rows where the semantics still removes undefined behaviour that LangRef states are listed and
pinned by tests ({ref "limits-known-gaps-pinned-by-tests"}[Limits]).

*The running example.* `UndefinedBehavior.md` shows immediate UB on a function `@f` that divides 3
by its argument `%v` on one branch only. A caller `@main` is added for "The LLVM frame", where the
example recurs. `ll_module%` reads the text with the front end when the definition is elaborated, as
a proof does ({ref "front-end"}[Reading a module]):

```lean -show
namespace LLVM2LeanManual.SemanticsMachine
open LLVM2Lean LLVM2Lean.IR
```

```lean
def ubMod : Module := ll_module% "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-\
  n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @f(i1 %c, i32 %v) {
  br i1 %c, label %then, label %else
then:
  %div = udiv i32 3, %v
  br label %ret
else:
  br label %ret
ret:
  %r = phi i32 [ %div, %then ], [ 0, %else ]
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f(i1 true, i32 3)
  ret i32 %r
}
"
```

The function `endOfF` runs `@f`, function 0, as the entry function on the interpreter's driver ("The
executable run"). Its seven arguments are the default configuration `{}`; the module; the setup,
which initialises the module and returns the call of `@f` with `args` (`Val.int 1 (.val b)` is the
`i1` value `b`); the zero oracles, which answer every choice with 0 ("Oracles"); an observer, which
folds each configuration, as it was before its step, and that step's events into a value, here one
that keeps nothing; the fuel, at most 1000 steps; and the observer's starting value, here `()`. It
returns how the run halted, paired with the observer's value, which `.1` drops: `.done` with the
events and the end with its final state, the end a return `.ok (.ret v)`, an unwinding `.ok (.unwind
p)` or an outcome `.error o`; `.outOfFuel` with the events so far; or `.stuck`, when the setup or a
step never ends.

```lean
def endOfF (c : Bool) (v : Nat) : String :=
  let args := [Val.int 1 (.val (BitVec.ofBool c)), Val.int 32 (.val (BitVec.ofNat 32 v))]
  match (Exec.run {} ubMod (Exec.callSetup ubMod 0 args) FVM.Orc.zero
      (fun _ _ _ => ()) 1000 ()).1 with
  | .done _ (.ok (.ret (.int _ (.val x))), _) => s!"returns {x.toNat}"
  | .done _ (.error (.ub why), _) => s!"ub: {why}"
  | _ => "another end"

#guard endOfF false 0 == "returns 0"

/-- info: ub: udiv: divisor may be zero -/
#guard_msgs in
#eval IO.println (endOfF true 0)
```

Called as `f(false, 0)`, the run returns 0, since the `udiv` never runs; called as `f(true, 0)`,
it ends in `ub` at the `udiv`, naming the rule it breaks. Hence the guide's point:
executing the division before the branch would make `f(false, 0)` UB.

`UndefinedBehavior.md` also allows _time travel_: when the calls before a UB are `willreturn`,
they are sure to return, so the UB is sure to come, and an optimiser may erase their observable
behaviour, such as a `printf` call's output ("Time Travel"). An outcome
keeps what came before it, so the readings of UB as an outcome and as any behaviour differ there.
The output functions the semantics runs itself, `puts`, `putchar` and `printf`, are sure to
return only when the call is `willreturn`: otherwise an environment answer may end the process
with a trap or block the call for ever, before its effects
({ref "library-output-as-trace-events"}[Library functions]). So a target that drops such a call
before a later UB does not refine the source ({ref "refinement-time-travel"}[Refinement, "Time
travel"]).

They agree on every safety claim: with UB read as any behaviour, a program's behaviours meet a
specification exactly when, at every oracle, internal and environment alike, the run reaches no
UB and meets it ({name FVM.SemM.behAny_iff_exc}`SemM.behAny_iff_exc`;
{ref "machine-layer-time-travel" (remote := "fvm")}[FVM's time travel]). The specification must
rule out some behaviour, since one that allows everything holds of a UB run under the second
reading only. So the safety claims read UB as an outcome. A refinement needs the other reading: a
compiler may turn a source that reaches UB into any target ({ref "refinement"}[Refinement]).

## Refusals come after decided UB
%%%
tag := "semantics-refusals-come-after-decided-ub"
%%%

Here a _refusal_ is the run-time answer `unsupported`; the front end's refusal of a module comes
before any step. One step may both commit UB that LangRef decides and reach something the semantics
does not model. A call is the usual case: an argument's attributes may make a `poison` argument UB,
while another attribute of the same call is not modelled. The semantics then raises `ub`: a step
answers {name LLVM2Lean.IR.unsupported}`unsupported` only after every check of the same step whose
UB LangRef decides. For a call ({name LLVM2Lean.IR.beginCall}`beginCall`), these are the checks of
the callee and of the arguments, and on an intrinsic call the intrinsic's own run; for a volatile
access, those of its pointer and its alignment.

Answering `unsupported` first would turn a real UB into no claim, a bug left unreported. Eight
exceptions remain, all in the semantics; this is their one list:

1. an ABI attribute that differs between the call site and the callee in a way that changes what
   the argument checks read, such as `byval` or `sret` on one side only: the call answers before
   its arguments are evaluated, and any other difference waits for them
   ({ref "attributes-abi-attributes-agree-at-a-call"}[ABI attributes agree at a call]);
2. on an intrinsic call, an ABI attribute other than `byval` and `sret` (which fall under 1), or an
   argument attribute the semantics does not model: answered after the argument checks, before the
   intrinsic runs, whose own UB is then not judged;
3. `printf`'s `*` field width or precision: answered where the format reaches it, before the later
   conversions' UB and the accesses' checks;
4. `printf`'s `%n` after a conversion the semantics does not run: answered after the accesses'
   checks and the call's other UB, but a `%s` after that `%n` is not read, so the UB of its read
   is not judged ({ref "library-coverage-and-readings"}[Library functions]);
5. `printf`'s `%n` under a `memory(...)` whose `argmem` is `read` and `inaccessiblemem` `readwrite`
   (with less inaccessible memory the call is UB first): answered after the accesses' checks, a
   read that only a right `none` forbids and a return that `noreturn` forbids, before the UB of a
   write error under a right that excludes `errno`;
6. `printf` over a heap that is not the whole memory, as under the memory model
   ({ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over]):
   answered before the format string is read;
7. a launched GPU thread's free of a pointer other than null, by `free`, `operator delete`, an
   exception's release or a `realloc` that succeeds: answered before the free's own checks in the
   heap, such as those of a double free or of a pointer that is not a block's start
   ({ref "threads-launched-gpu-threads-without-the-registry"}[Launched GPU threads without the
   registry]);
8. at a defined function's exit, a `dead_on_*` parameter whose written bytes are not known, after a
   write that may or may not be based on it or for an argument without provenance: answered there,
   before a later parameter's `initializes` exit write is judged
   ({ref "attributes-deadonunwind-and-deadonreturn"}[`dead_on_unwind` and `dead_on_return`]).

Two kinds of refusal are not exceptions: a call-site `memory(...)`, `nofree`, `speculatable` or
`writable` on an intrinsic call, answered after the intrinsic has run, and the deferred refusals
that follow. In a module that spawns ({ref "threads-the-machine-as-a-pool-program"}[the thread
tests]), some checks cannot be settled in the middle of a step, such as an
access to another thread's stack block that only the exemption of `alloca`s in `memory(...)` could
allow, or, under `nosync`, an atomic access, a fence, or a mutex, condition variable or C++ guard
call that may synchronise with another thread. The step notes the first such reason, goes on as
the reading that allows it would, and answers `unsupported` at its end, once the memory model has
judged its accesses ({ref "threads"}[Threads and GPU launches]).

# The machine
%%%
tag := "semantics-the-machine"
%%%

LLVM2Lean gives FVM one _frame semantics_
({ref "machine-layer-frame-semantics" (remote := "fvm")}[FVM's frame semantics]),
{name LLVM2Lean.IR.sem}`sem cfg m`, for a configuration `cfg` and a module `m`. It is a structure
of three functions, the primitives of FVM's machine:

- set up a call: build the frame of the callee's _activation_
  ({ref "glossary-a" (remote := "fvm")}[FVM's glossary]);
- step a frame: one step of the frame on top;
- resume a frame: give a frame suspended in a call its callee's result.

FVM derives from them every run of a call, and these runs are one semantics:

- the big step {name LLVM2Lean.IR.Module.call}`Module.call`, the meaning of a call, on which
  contracts and proofs are stated: a least fixpoint, which also gives a run that never ends its
  trace;
- the explicit-stack machine, the same primitives one step at a time over the machine's stack of
  frames; a whole program's run is the machine above the start frame, once the module is
  initialised;
- the executable run, which computes the machine's steps up to a number of steps, its _fuel_.

The configuration {name LLVM2Lean.IR.SemCfg}`SemCfg` holds the stack budget and the cost model that
counts the stack, whether `noalias` on a definition's parameters is checked exactly or left as an
assumption on callers ({ref "attributes-noalias"}[Attributes]), the floating-point configuration,
and limits that only the interpreter sets. It is a parameter, not state, so a theorem about stack
bounds compares two configurations. The default configuration, written `{}`, is `SemCfg.exact`: no
stack budget, the IR cost model, no interpreter limits, the exact `noalias` check and the default
floating-point configuration. The relaxed configuration, `SemCfg.relaxed`, differs only in
`noaliasExact := false`: `noalias` on a definition's parameters is then an assumption on callers,
not checked ({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]).

## The semantic monad
%%%
tag := "semantics-the-semantic-monad"
%%%

Every step runs in LLVM's semantic monad, FVM's {name FVM.SemM}`SemM` at LLVM's outcomes, state
and events: a computation that reads the two oracles, may stop at an outcome, updates a state, and
adds events to a trace that may be infinite
({ref "effects-layer-the-semantic-monad" (remote := "fvm")}[FVM's semantic monad]).
{name LLVM2Lean.IR.M}`M` is its instance over the whole memory.

The state {name LLVM2Lean.IR.StG}`StG H` is generic in its heap `H`. For a sequential run the heap
is the whole memory; under the memory model, a thread's heap guesses what each of its reads
returns and logs every access, and the model judges the guesses
({ref "memory-model"}[The memory model and atomic orderings]). The same instruction semantics thus
runs alone and under a memory model, with no second copy to keep in step.

Beside the heap, the state holds the counters of the oracles, the addresses of the module's globals
and functions, the live activations, each with its record of the limits it runs under
({ref "attributes-terms-used-throughout"}[Attributes]), the C++ runtime's caught exceptions, the
exit handlers that `__cxa_atexit` registered, and the pointers the environment may hold. The field
{name LLVM2Lean.IR.StG.sig}`sig` holds the thread's own signal state, what only its own thread
writes: its mask, the contexts of the handlers it runs, a forced delivery, the mask a waiting call
saves and its alternate signal stack. No step changes it except a thread's start, which keeps
its creator's mask only. `StG` and its fields are declared in
{ref "reference-llvm2leanirsemstate"}[`LLVM2Lean.IR.Sem.State`].

Most fields change only through named setters, each with `@[simp]` lemmas that say which field it
changes and that it keeps the others, which keep small the goals of `vcgen`, the program logic's
generator of verification conditions.

## The LLVM frame
%%%
tag := "semantics-the-llvm-frame"
%%%

LLVM's frames ({name LLVM2Lean.IR.CallFrame}`CallFrame`), each the state of an activation
({ref "glossary-f" (remote := "fvm")}[FVM's frame]), are of two sorts. The frame of a defined
function ({name LLVM2Lean.IR.FnFrame}`FnFrame`) holds the function, the basic block it runs, the
index `pc` of the next instruction in that basic block, and its value environment, the values the
basic block can read ({ref "front-end-dominator-scoped-environments"}[Dominator-scoped
environments]).
What a call binds on entry is in {ref "calls-entering-a-function-and-resuming-its-caller"}[Calls].

The other sort is FVM's environment frame
({ref "effects-layer-environment-frames" (remote := "fvm")}[FVM's environment frames]), for a call
of a declaration other than an intrinsic, whose code the module does not have. A built-in C library
or C++ runtime function runs the semantics' own rules in it; a call of another standard-library
function is `unsupported`; for any other declaration, the environment decides what it does
({ref "calls-external-calls-are-environment-frames"}[Calls]). A frame of either sort ends by
returning a value or by unwinding with an exception
({ref "calls-how-a-frame-ends-return-or-unwind"}[Calls]).

One environment frame belongs to no call: the _start frame_, below the entry function of a whole
program's run. When the entry function returns into it, it runs the exit handlers that
`__cxa_atexit` registered, then ends the run with the entry function's result
({ref "library-allocation-and-the-ends-of-the-program"}[Library functions]).

A step of a defined function's frame ({name LLVM2Lean.IR.fnStep}`fnStep`) runs the instruction at
`pc`, or the basic block's terminator when `pc` is past the last instruction. A call does not finish
in the step that makes it: the frame is suspended at the call's `pc`, and the machine sets up the
callee's frame above it. When the callee returns, a `call` binds the result at its level of the
value environment and the frame resumes at `pc + 1`; an `invoke`, a terminator, takes its normal
edge instead, or its landing pad if the callee unwinds. So a call is a machine step like any other,
and a `tail` call can hide its caller's stack blocks while the callee runs
({ref "calls-tail-calls"}[Calls]). An intrinsic call runs within its caller's step and sets up no
frame ({ref "intrinsics-an-intrinsic-runs-in-its-callers-frame"}[Intrinsic functions]).

*The running example, on the machine.* `@main` calls `f(true, 3)`. The run that follows lists,
before each machine step, what the configuration is about to do, and the number of suspended
frames under it; the observer records it:

```lean
def fname (f : FnId) : String := (ubMod.funcs[f]?.map (·.name)).getD "?"

def shape : MCfg → String
  | (.call c st, _) =>
    let callee := match c.code with | .fn f => s!"@{fname f}" | _ => "?"
    s!"set up a call of {callee}; {st.length}"
  | (.exec (.fn fr) st, _) => s!"step @{fname fr.fn}, block {fr.blk}, pc {fr.pc}; {st.length}"
  | (.exec (.env _) st, _) => s!"step the start frame; {st.length}"
  | (.ret _ st, _) => s!"return; {st.length}"

def mainSteps : Array String :=
  (Exec.run {} ubMod (Exec.callSetup ubMod 1 []) FVM.Orc.zero
    (fun acc x _ => acc.push (shape x)) 100 #[]).2

/--
info: set up a call of @main; 1
step @main, block 0, pc 0; 1
set up a call of @f; 2
step @f, block 0, pc 0; 2
step @f, block 2, pc 0; 2
step @f, block 2, pc 1; 2
step @f, block 3, pc 0; 2
return; 2
step @main, block 0, pc 1; 1
return; 1
step the start frame; 0
return; 0
-/
#guard_msgs in
#eval for l in mainSteps do IO.println l
```

What to notice: the call at `pc 0` suspends `@main` over the start frame, and `@main` resumes at
`pc 1` once `@f` returns. In `@f`, the branch, the `udiv`, the jump and the `ret` are one step each;
the `phi` takes none, being a parameter of `%ret` (next section). The front end numbers basic blocks
in its own order: `%then` is number 2, `%ret` number 3. The start frame then ends the run.

## A jump enters its basic block at the start
%%%
tag := "semantics-a-jump-enters-its-block-at-the-start"
%%%

A jump enters its target basic block at its first instruction, `pc = 0`, never in the middle. LLVM's
`phi` instructions, which pick a value by the basic block the jump came from, become the parameters
of their basic block in the front end ({ref "front-end-elaboration"}[Reading a module]). A jump
({name LLVM2Lean.IR.takeJump}`takeJump`) reads its arguments in the value environment of the basic
block it leaves, binds them as the target's parameters and enters the target at `pc = 0`: in the
running example, the jump from `%then` passes `%div` as the parameter that `%r` became. A call
likewise starts its callee at the first instruction of the entry block.

This is the third of FVM's rules for a frame semantics, after one frame semantics per setting and
primitives that neither call nor loop
({ref "machine-layer-three-rules-for-a-frame-semantics" (remote := "fvm")}[FVM's three rules]).
With it, a function's run is a sequence of basic blocks, each run from its start to its terminator,
and the program logic reasons on that view, proving a fact about a basic block by induction on its
instructions ({ref "program-logic"}[The program logic]).

## The explicit-stack machine
%%%
tag := "semantics-the-explicit-stack-machine"
%%%

LLVM calls run on FVM's machine: a loop over the machine's stack of frames, whose step sets up a
call's frame, takes one step of the frame on top, or resumes the frame below with a result
({ref "machine-layer-the-big-step-and-the-machine" (remote := "fvm")}[FVM's big step and machine]).
For LLVM, one machine step is thus one instruction, one terminator, one step of an environment
frame, the setup of a call or a return into the caller; an intrinsic call is part of its
instruction's step. FVM proves the machine equal to the big step for every frame semantics whose
steps always end ({ref "machine-layer-why-the-machine-equals-the-big-step" (remote := "fvm")}[why
the machine equals the big step]).

LLVM's frame steps always end, at every oracle and from every state
({name LLVM2Lean.IR.sem_total}`sem_total`): they make no call, since a call is returned to the
machine rather than made, and use none of `iter`, `partial_fixpoint` and `stuck`, the only ways a
step in the semantic monad diverges; the loops they do contain always end
({ref "from-fvm-each-frame-step-terminates"}[Each frame step terminates]). So FVM's adequacy
theorems hold for LLVM
({ref "trace-layer-adequacy-of-the-machine" (remote := "fvm")}[FVM's adequacy]): the big step of a
call is the run of the machine's steps at fixed oracles
({name LLVM2Lean.IR.llvm_callBig_run_eq}`llvm_callBig_run_eq`), and every call halts, runs forever
with a finite trace, or runs forever with an infinite one
({name LLVM2Lean.IR.llvm_callBig_classify}`llvm_callBig_classify`).

The big step hides the steps between a call and its return, which some questions need: a thread
takes one machine step at a time between other threads' steps ({ref "threads"}[Threads and GPU
launches]), a stack bound counts the stack bytes held at each step, and the `mustprogress` rule asks
whether one function's frame makes progress ({ref "progress"}[Termination and progress]).

Control that LLVM's frames do not describe is added by wrapping the frame semantics, not by
changing it. A wrapper takes a frame semantics and the language's hooks and gives a frame semantics,
so FVM's big step, machine and theorems apply to the result as they are. Two wrappers are in
the library FrameWrap ({ref "from-fvm-the-frame-wrappers"}[The frame wrappers]), and the semantics
uses the first. {name FrameWrap.withJump}`withJump` runs jumps that leave several frames at once
({ref "jumps"}[Non-local jumps]). {name FrameWrap.withEntry}`withEntry`, which the semantics does
not use, lets the environment push a call, such as a signal handler, above the frame on top before
each of its steps. It runs the calls
it takes as primitives as frames of its own, so that an entry may also come between two steps of a
primitive. When it never enters and names no primitive, the wrapped call is the plain call
({name FrameWrap.callBig_withEntry_never}`callBig_withEntry_never`); on states where it enters
nothing, which the plain semantics keeps, for a part of the semantics whose calls reach no primitive
and whose steps are relocatable, the two refine each other frame-wise
({name FrameWrap.withEntry_frameRefinedBy}`withEntry_frameRefinedBy`,
{name FrameWrap.withEntry_frameRefinedBy_rev}`withEntry_frameRefinedBy_rev`).

# Oracles
%%%
tag := "semantics-oracles"
%%%

LangRef leaves many results open. The semantics resolves each such choice by reading an _oracle_,
a function from positions to numbers, at the position that a counter of the state gives, then
advancing the counter
({ref "effects-layer-reading-an-oracle-by-index" (remote := "fvm")}[reading an oracle by index]).
There are two ({name FVM.Orc}`Orc`): the _internal_ oracle resolves the choices that LangRef leaves
to the implementation, and the _environment_ oracle gives the answers of what lies outside the
program ({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[FVM's
internal choices and environment answers]).

The internal choices include the value `freeze` gives `undef` or `poison`
({ref "types-and-values-freeze"}[Types and values]), the results of floating-point operations that
LangRef leaves open ({ref "floating-point-floating-point-results-as-choices"}[Floating point]),
the addresses of memory blocks ({ref "pointers-block-addresses-as-internal-choices"}[Pointers])
and whether an allocation succeeds ({ref "library-allocations-that-may-fail"}[Library
functions]). The environment answers decide what an external call does ({ref "calls"}[Calls]) and
whether a volatile access traps ({ref "memory"}[Memory]).

Fixing both oracles makes a run deterministic. So one definition serves as specification and as
interpreter: a claim about every run is a claim at every oracle, and the interpreter runs at fixed
oracles, by default the zero oracles, and in its other modes at others
({ref "fidelity-the-interpreter"}[Fidelity]). A run can also be replayed at the answers it read
({ref "effects-layer-replaying-a-run" (remote := "fvm")}[replaying a run]).

The oracles are two because a refinement treats them apart: its two programs share the environment
oracle, while the source's internal choices may be picked to match the target's
({ref "choice-layer-two-oracles-in-a-refinement" (remote := "fvm")}[two oracles in a refinement]).
With one oracle, a target that hard-codes an external call's result would refine its source.

## Environment answers and their positions
%%%
tag := "semantics-environment-answers-and-their-positions"
%%%

An external call that is not a built-in reads the environment oracle at positions that do not depend
on its attributes, `allockind` aside: an allocator's first step first reads whether the allocation
is elided. Then one answer per byte of each memory block the environment can reach decides that
byte, whatever `memory(...)`, `readonly` or `nofree` say
({name LLVM2Lean.IR.Mem.havocPlan}`Mem.havocPlan`); then one answer decides the call's action, such
as returning, exiting, aborting or calling back into the module, whatever its attributes say. The
attributes only decide which answers take effect: an action they forbid is replaced by one they
allow, a return where they allow it, and a byte the call may not write is left as it was. A
built-in output call likewise reads one answer for how it ends, `willreturn` or not.

Two programs that differ only in their attributes then read the same answers at the same positions,
so they can be compared at one environment oracle, in a refinement or when an optimiser infers an
attribute; were it otherwise, adding one would shift every later answer. What each action does is in
{ref "calls-environment-actions-and-callbacks"}[Calls], and what an external call does to memory in
{ref "calls-what-an-external-call-does-to-memory"}[Calls].

## Safety at every oracle
%%%
tag := "semantics-safety-at-every-oracle"
%%%

A safety claim holds at every oracle. {name LLVM2Lean.IR.SafeCallAt}`SafeCallAt cfg m c s₀` says
that, whatever the two oracles answer, the run of the call `c` from the state `s₀` commits no UB, as
an outcome or as a property of the run, and ends in no outcome of kind `unsupported` (`unsupported`
or `illFormed`). The rest is in {ref "progress-the-safety-claims"}[Termination and progress, "The
safety claims"].

Every choice thus counts against the program: it must be safe whichever way each one goes. A
program safe for one resolution of its choices may not be for another, an address or the bits of a
NaN, and the compiler and the environment pick them, not the prover
({ref "effects-layer-safe-runs" (remote := "fvm")}[FVM's safe runs]). How a proof discharges the
quantifier is in {ref "program-logic"}[The program logic].

# The executable run
%%%
tag := "semantics-the-executable-run"
%%%

The interpreter computes the _executable run_ ({name LLVM2Lean.IR.Exec.run}`Exec.run`): the
machine's steps in FVM's fuelled loop, a tail-recursive function that stops after as many steps as
its fuel ({ref "effects-layer-the-executable-run" (remote := "fvm")}[FVM's executable run]). The
machine itself, a least fixpoint, cannot be computed for long: its unfolding is not tail-recursive,
and does not survive the ten million steps of a differential test on the native stack.

An executable run that ends within its fuel is the whole program's run at the same oracles, trace
and result alike, once an exception leaving the entry function is read as `trap`
({name LLVM2Lean.IR.Exec.runAt_of_done}`Exec.runAt_of_done`), so a test of the interpreter is a test
of the semantics. One that runs out of fuel is a timeout: it keeps the events so far, and nothing is
claimed from it.

Output needs no observer of its own: the output to an outside stream is the bytes of the trace's
`out` events for it ({name LLVM2Lean.IR.Exec.output}`Exec.output`), standard output those of
stream 1 ({name LLVM2Lean.IR.Exec.stdout}`Exec.stdout`), and the input read from a stream
the bytes of its `inp` events ({name LLVM2Lean.IR.Exec.input}`Exec.input`;
{ref "library-output-as-trace-events"}[Library functions]). So the same theorem covers what the
interpreter prints and reads. Tests also run single computations of the monad at fixed oracles, through the
module `LLVM2Lean.IR.Sem.Harness`.

# Coverage and readings
%%%
tag := "semantics-coverage-and-readings"
%%%

The constructs of this chapter's sources:

- LangRef's Introduction: the textual form of the IR is modelled; the in-memory and bitcode forms
  are not about semantics, since LangRef makes them equivalent to the text;
- `UndefinedBehavior.md`, "Immediate UB": modelled, as the outcome `ub` at the step of each rule;
- `UndefinedBehavior.md`, "Time Travel": modelled for safety, where the two readings agree;
  refinement reads UB as any behaviour ({ref "refinement"}[Refinement]);
- a program that is not well formed and reaches a check at run time: `illFormed`, of kind
  `unsupported`; no run of a call of a checked module ends in it, under the assumptions of
  {name LLVM2Lean.IR.Sound.Module.call_not_illFormed}`Module.call_not_illFormed` on the built-ins,
  the environment's actions, the arguments and the start state, the first two proved only for a
  module whose only declarations are intrinsics, and the first false for one that declares a
  built-in that can set `errno`
  ({ref "front-end-the-checker-is-sound"}[Reading a module]);
- an exception unwinding out of the entry function, a thread's start function or an exit handler:
  `trap`, as the C++ runtime's `std::terminate`
  ({ref "calls-uncaught-exceptions-cleanups-then-trap"}[Calls]).

The readings this chapter states:

- refusals come after the decided UB of the same step, save the few exceptions listed in
  {ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB];
- a program that is not well formed is never `ub`, and a cut run is set aside by every claim
  ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]);
- where LangRef is unclear, the one rule of
  {ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome], with its
  named deviations and known gaps.

```lean -show
end LLVM2LeanManual.SemanticsMachine
```
