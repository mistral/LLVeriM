import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Termination and progress" =>
%%%
tag := "progress"
%%%

LLVM makes some runs that never end undefined. A function marked `mustprogress` must "return,
unwind, or interact with the environment in an observable way", where to _unwind_ is to leave by an
exception; one marked `willreturn` must return control to a point in the call stack; and a loop
whose _latch_, the block that jumps back to its header, carries `llvm.loop.mustprogress` must end
or interact in the same way (LangRef `c46feed`, "Function Attributes", "'`llvm.loop.mustprogress`'
Metadata"). A run that breaks one of these rules has _undefined behaviour_ (UB), a run the program
must never have ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]).

A rule of another kind concerns the stack: LangRef makes an `alloca` undefined when the stack has no
room for it, at a size that the backend fixes and the IR does not show ("'`alloca`' Instruction").

No step of a run throws `ub` for these rules. Each is a property of a whole run that never ends,
or ends by `exit` or a trap while a `willreturn` call is still running, or of a machine the IR does
not describe. This chapter explains how LLVM2Lean states them, claims their absence, refutes them
and finds them:

:::table +header
*
  * part
  * what it gives
*
  * the violations, of functions and of loops
  * who owes progress, what counts as progress, and which runs break the rules
*
  * the safety claims
  * what a proof of safety rules out and what it allows
*
  * the modular rule and the detector
  * how a proof refutes a violation, and how the interpreter finds one
*
  * stack budgets
  * the claim for a given amount of stack
:::

The rules' wording is in {ref "attributes-mustprogress-and-willreturn"}[`mustprogress` and
`willreturn`] and {ref "metadata-loop-metadata"}[Loop metadata]. The proof rules over runs are
FVM's; LLVM2Lean chooses which steps count as progress and which calls owe it
({ref "from-fvm-progress"}[What LLVM2Lean takes from FVM, "Progress"]).

# Violations of mustprogress and willreturn
%%%
tag := "progress-violations-of-mustprogress-and-willreturn"
%%%

Every run of a call is of one of three kinds: it halts, with a return or an outcome; it diverges
after finitely many events, a _silent divergence_; or it diverges emitting events forever
({ref "trace-layer-three-kinds-of-run" (remote := "fvm")}[FVM's manual, "Three kinds of run"]).
The classification holds of LLVM's machine because each of its steps terminates,
{name LLVM2Lean.IR.sem_total}`sem_total` ({ref "from-fvm-each-frame-step-terminates"}[Each frame
step terminates]). The semantics gives each run a _value_: its events and its result, or, for a
divergence, its events alone. Divergence is not UB in itself: a server may loop forever.

An activation ({ref "glossary-a" (remote := "fvm")}[FVM's glossary]) includes its callees' steps;
its _depth_ is the number of frames from the bottom of the machine's stack up to its own, so its
callers are below it ({ref "trace-layer-depths-and-requirements" (remote := "fvm")}[FVM's manual,
"Depths and requirements"]). It _owes progress_ when its function or its call carries
`mustprogress`, or `willreturn`, which implies it
({ref "progress-activations-that-owe-progress"}[Activations that owe progress]).

A run violates `mustprogress`, {name LLVM2Lean.IR.MPViol}`MPViol`, when an activation that owes
progress makes none forever: no event, no step that counts as progress
({ref "progress-what-counts-as-progress"}[What counts as progress]), no return, and no excuse from
a callee that owes nothing and never returns. This is FVM's _quiet divergence_ of an activation, a
silent one in which no step counts
({ref "trace-layer-silent-divergence-of-an-activation" (remote := "fvm")}[FVM's manual, "Silent
divergence of an activation"]). No step can report it, since a run that has spun a million times
may progress at the next one; the safety claims rule it out
({ref "progress-the-safety-claims"}[The safety claims]).

A violating run is UB, yet its value keeps the events emitted before it fell quiet
({name LLVM2Lean.IR.mpViol_run}`mpViol_run`): the UB lies in what the safety claims rule out.
Erasing those events would be _time travel_, UB reaching back over observable behaviour, which
LLVM's UB guide allows only around `willreturn` calls (UndefinedBehavior.md at `c46feed`, "Time
Travel"; {ref "refinement-time-travel"}[Refinement, "Time travel"]). Keeping them is a _reading_,
the semantics' choice where LangRef is unclear
({ref "readings-ub-after-the-events-before-a-silent-suffix"}[UB after the events before a silent
suffix]).

LangRef is unclear in two more places here, and in a third for loops
({ref "progress-loops-that-owe-progress"}[Loops that owe progress]), which the semantics reads both
ways at once: whether only the direct callee excuses its caller or any callee further up the chain
does, and whether the steps that count as progress without an event are the atomic accesses that may
synchronise, or every atomic access, fence and built-in that may synchronise. The _literal_ reading
(FVM's direct one) takes the first of each and finds more UB; the _transitive_ reading takes the
second of each and finds less:

-  `f` and `g` owe progress, `f` calls `g`, and `g` calls `h`, which owes nothing and spins on
  nothing, with no event and no step that counts as progress. Under the literal reading `h` excuses
  `g` but not `f`, whose direct callee `g` owes progress: `f` is in violation. Under the transitive
  reading `h` excuses both.
-  A `mustprogress` function that spins on a `monotonic` atomic load is in violation under the
  literal reading, and progresses under the transitive one.

UB grows along every choice, so the two readings bound every combination: what the transitive
reading finds, every combination finds, and what any combination finds, the literal reading finds.
UB is what both find. A run only the literal reading blames is _undecided_: the semantics does not
say whether it is UB, and the safety claims rule it out, so no proof relies on either reading.

## What counts as progress
%%%
tag := "progress-what-counts-as-progress"
%%%

Progress is an event, or one of a few steps that emit none but count. LLVM2Lean has three events
({ref "bases-events-histories-and-streams" (remote := "fvm")}[FVM's manual, "Events, histories and
streams"]):

- the return of a call to an external function, unless the call's `memory(...)` lets it write
  nothing, and so do no I/O or synchronisation
  ({ref "calls-external-calls-are-environment-frames"}[External calls are environment frames]);
- the bytes a built-in output function writes ({ref "library-output-as-trace-events"}[Output as
  trace events]);
- `llvm.sideeffect` ({ref "intrinsics-general-intrinsics"}[General intrinsics]), which a volatile
  access also emits, LangRef counting it as an interaction
  ({ref "memory-volatile-accesses"}[Volatile accesses]).

Atomic accesses and fences are memory operations, not events
({ref "readings-atomic-spins-are-silent"}[Atomic spins are silent]). LangRef's `mustprogress` counts
"other synchronization" as interaction, and its `nosync` counts among memory operations only
"`atomic` accesses that enforce an order, thus not "unordered" and "monotonic"" ("Function
Attributes"); C++'s forward-progress rule (ISO/IEC 14882:2020, \[intro.progress\]), which
`mustprogress` follows, counts every atomic operation and fence.
{name LLVM2Lean.IR.progAt}`progAt` gives the steps that count without an event:

- an atomic access ordered more strongly than `monotonic` counts under both readings, unless its
  scope is `syncscope("singlethread")`, which orders it only against the same thread;
- a weaker or single-thread access, a fence, and a built-in that may synchronise without an event
  count under the transitive reading only: an allocation function, whose deallocation "synchronizes
  with" the next allocation (ISO/IEC 9899:2018, 7.22.3p2), or output that writes nothing;
- a call of a function with `allockind`, the attribute that marks an allocation function, counts
  under neither, whether the module writes it or LLVM gives it to `malloc`, `calloc`, `realloc` and
  `free` by name: LangRef lets each such call be served by "a virtual, side-effect-free allocator"
  ("Function Attributes", `allockind`).

The reasons are the readings' ({ref "readings-progress-through-atomics-and-built-ins"}[Progress
through atomics and built-ins], {ref "readings-allocation-calls-and-progress"}[Allocation calls and
progress]).

A thread-library call such as `pthread_mutex_lock` is `unsupported` in the sequential machine, an
end on which the semantics makes no claim; a module that declares one runs in FVM's thread pool
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]), whose safety claim
holds only of a module that owes no progress ({ref "limits-no-progress-judgement-for-threads"}[No
progress judgement for threads]).

## Activations that owe progress
%%%
tag := "progress-activations-that-owe-progress"
%%%

Who owes progress is read by {name LLVM2Lean.IR.mpAt}`mpAt`: a call site's function attributes add
to the callee's ({ref "attributes-call-site-attributes"}[Call site attributes]); an external
function's frame owes it by its declaration or its call site, since the environment may spin as well
as the program; the start frame below a whole program owes nothing.

LangRef excuses some silence: "If a `mustprogress` function calls a function not marked
`mustprogress`, and that function never returns, the program is well-defined" ("Function
Attributes"). An activation that owes nothing and never returns thus excuses its caller: FVM's
_excuse_ ({ref "trace-layer-excuses" (remote := "fvm")}[FVM's manual, "Excuses"]). A call of
`puts`, `putchar` or `printf` not marked `mustprogress` is one when the environment blocks it for
ever, which it may unless the call is `willreturn` ({ref "refinement-time-travel"}[Time travel]).
A run only the literal reading blames is {name LLVM2Lean.IR.MPUndecided}`MPUndecided`
({ref "readings-the-two-readings-of-the-mustprogress-carve-out"}[The two readings of the
`mustprogress` carve-out]).

LLVM settles one family of these runs itself. It marks `willreturn` a `mustprogress` definition that
only reads memory, whatever it calls, and may then delete a call of it; no callee excuses a
`willreturn` activation, so a claim relying on the transitive excuse there would certify a program
whose call LLVM 23.1.6 deletes. So a run in which such an activation, of a definition the
semantics recognises as one LLVM marks, is in violation with only its direct callee excusing it,
even counting the transitive reading's progress steps, is UB under both readings
({ref "readings-willreturn-inferred-past-the-carve-out"}[`willreturn` inferred past the carve-out]).

## The `willreturn` obligation
%%%
tag := "progress-the-willreturn-obligation"
%%%

LangRef: "If an invocation of an annotated
function does not return control back to a point in the call stack, the behavior is undefined"
("Function Attributes"). The violation, {name LLVM2Lean.IR.WillRetViol}`WillRetViol`, is a run that,
from one of the activation's states, never goes below its depth, whatever events it emits, or ends
with `exit` or a trap (such as `llvm.trap` or `abort`) while the activation is live
({ref "trace-layer-activations-that-owe-a-return" (remote := "fvm")}[FVM's manual, "Activations
that owe a return"]).

The text asks for a return, not for progress: events do not help, and no callee excuses. An unwind,
an exception leaving the call ({ref "calls-how-a-frame-ends-return-or-unwind"}[How a frame ends]),
returns control to the call stack, so it counts as a return. Running out of memory or stack, or
being _cut_ for breaking an assumption about the environment, is no violation: of the ends that come
while the activation is live, only the run's defined ends, `exit` and the traps, are _leaving_ ends;
exhaustion is allowed, and a cut run is no run of the program.

# Loops that owe progress
%%%
tag := "progress-loops-that-owe-progress"
%%%

A loop whose latch carries `llvm.loop.mustprogress` owes progress in its own right, in a function
that may owe none: the metadata "corresponds to the `mustprogress` function attribute" (LangRef,
"'`llvm.loop.mustprogress`' Metadata").

The loop that owes is LLVM's loop of the flagged latch's header: the natural loop of all the
header's back edges, the edges into it from blocks it dominates
({name LLVM2Lean.IR.Module.mpLoop}`Module.mpLoop`). The front end records a dominator tree with each
function, but the well-formedness check verifies only that each dominance it states holds, not that
it states all; a tree that omitted one would hide a back edge, so the semantics computes dominance
from the edges. A flag on a branch that ends no back edge makes nothing owe, as in LLVM.

LLVM gives a loop an identifier only when all its latches carry the same _self-referential_ node, a
metadata node whose first operand is itself. A flagged loop without one is _open_: LangRef does not
say whether it owes progress, so it owes under the literal reading only, and a run blamed on it is
undecided ({ref "readings-loops-flagged-llvmloopmustprogress"}[Loops flagged
`llvm.loop.mustprogress`]). The front end lists the open loops in a table of the module, in the
module a proof reads through `ll_def` as in the one the interpreter runs.

A run breaks the loop's obligation, {name LLVM2Lean.IR.LoopMPViol}`LoopMPViol`, when from some
reachable state:

- it makes no progress forever and never goes below the loop's activation;
- that activation stays in the loop's blocks: its current block, or the block of its call while a
  callee runs;
- no callee excuses it.

A run that leaves the loop and comes back infinitely often is no violation: each time, the loop
ended, which is all the metadata asks. In an activation that owes progress anyway, a loop violation
is a violation of the function
({name LLVM2Lean.IR.loopMPViol_imp_mpViol_of_owes}`loopMPViol_imp_mpViol_of_owes`), so the
metadata adds UB only where the function owes none.

# The safety claims
%%%
tag := "progress-the-safety-claims"
%%%

{name LLVM2Lean.IR.SafeCallAt}`SafeCallAt cfg m c s₀` is the claim that a proof about a call
establishes, for the module `m`, the call `c`, its start state `s₀`, and the semantics'
configuration `cfg`, which among other fields sets an optional stack budget
({ref "progress-stack-budgets"}[Stack budgets]) and whether `noalias`, the parameter attribute
promising that, during the call, memory modified through the parameter is accessed through no other
pointer, is checked.

The claim holds at every _oracle_. An oracle answers the choices LangRef leaves open, such as a new
block's address or an external call's result ({ref "semantics-oracles"}[Oracles]); the compiler and
the environment make them, not the prover ({ref "semantics-safety-at-every-oracle"}[Safety at every
oracle]). At each oracle the run has no UB, neither an outcome of kind `ub` nor a violation of the
last two sections, and never ends in `unsupported` or `illFormed`.

`unsupported` and `illFormed` make the claim false, never vacuously true: a run that leaves the
modelled fragment, or reaches a check that the well-formedness checker guarantees never fails, has
no meaning, and a claim that held of it would certify a program the semantics does
not describe ({ref "semantics-runs-and-outcomes"}[Runs and outcomes];
{ref "from-fvm-outcome-kinds"}[Outcome kinds]).

The claim judges violations under the literal reading.
{name LLVM2Lean.IR.safeCallAt_iff_exact}`safeCallAt_iff_exact` says what that buys: the claim holds
exactly when, at every oracle, the run has no UB that both readings find, is not undecided, and ends
in no bad outcome. Run by run:

:::table +header
*
  * a run that
  * the claim
*
  * ends in `ub`
  * rules it out
*
  * ends in `unsupported` or `illFormed`
  * rules it out
*
  * ends in `oom` or `stackOverflow`, out of memory or of stack
  * allows it ({ref "progress-stack-budgets"}[Stack budgets])
*
  * ends in `exit` or a trap
  * allows it, unless a live activation owes `willreturn`
*
  * ends in `cut`, for breaking a named assumption about the environment
  * allows it: not a run of the program
    ({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment])
*
  * diverges with infinitely many events
  * allows it, unless an activation that owes `willreturn` never returns
*
  * diverges silently
  * allows it, unless an activation or a loop that owes progress makes no progress forever without
    excuse, or an activation that owes `willreturn` never returns
*
  * is undecided
  * rules it out
:::

The claim is FVM's _safe run_ at LLVM's parameters
({ref "effects-layer-safe-runs" (remote := "fvm")}[FVM's manual, "Safe runs"]) plus LLVM's loop
violation, so FVM's routes to a safe run apply, the loop violation refuted besides
({ref "progress-the-modular-rule"}[The modular rule]).

Three claims are built from it; the module's alias metadata makes promises beyond its attributes,
judged apart ({ref "metadata-the-alias-judgement"}[The alias judgement]):

-  the claim at the default configuration, `SemCfg.exact`, checks `noalias` on a definition's
  parameters
  ({ref "attributes-noalias"}[`noalias`]) but not the metadata: the claim for a binary built with
  the metadata stripped;
-  {name LLVM2Lean.IR.SafeCall}`SafeCall` adds the metadata's judgement, for a binary that keeps it;
  a refutation of the first claim refutes it;
-  the claim at the relaxed configuration, `SemCfg.relaxed`, leaves `noalias` an unchecked caller
  assumption ({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]),
  for proofs in the program logic that call, while a checked `noalias` parameter is live, a callee
  whose arguments get _shadows_, entries of its activation's record
  ({ref "attributes-terms-used-throughout"}[Terms used throughout]), which the checked claim puts
  out of reach.

A threaded run has a claim of its own, which holds only of a module that owes no progress
({ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run]).

# The modular rule
%%%
tag := "progress-the-modular-rule"
%%%

A proof of progress must work when callees may wait forever: a `mustprogress` function calling a
function without `mustprogress` that waits forever, making no progress, is safe only by the excuse,
which its proof must use.

One `wp` on the big step, a weakest precondition of the call's whole run as one computation
({ref "program-logic"}[The program logic]), cannot carry that proof: two runs with the same value, a
divergence with the same events, may be judged differently, one where a `mustprogress` frame spins,
one where a callee that owes nothing does. So the violation is refuted activation by activation.

Each activation that owes progress proves it with a _measure_, a value in a well-founded order, that
each of its own steps without an event decreases
({ref "logic-layer-well-founded-measures" (remote := "fvm")}[FVM's manual, "Well-founded
measures"]). A call that emits an event needs nothing. A call that returns without one leaves the
measure lower than it was at the call, whatever the callee did meanwhile; a callee that owes no
progress and never returns excuses it.

{name LLVM2Lean.IR.llvm_activation_ok}`llvm_activation_ok` is FVM's per-activation rule on LLVM's
machine ({ref "trace-layer-the-per-activation-rule" (remote := "fvm")}[FVM's manual, "The
per-activation rule"]); its premise that a step changes the depth by at most one holds of every
frame semantics ({ref "trace-layer-adequacy-of-the-machine" (remote := "fvm")}[FVM's manual,
"Adequacy of the machine"]). It concludes that no state the activation reaches starts a violation of
its own.
{name LLVM2Lean.IR.noMPViol_of_frameOK}`noMPViol_of_frameOK` glues: if that holds of every live
activation that owes progress, at every reachable state, the run has no violation.

A loop that owes progress has a rule of its own,
{name LLVM2Lean.IR.noLoopMPViol_of_measure}`noLoopMPViol_of_measure`: a measure that each step
without an event decreases while the activation stays in the loop, calls discharged as above. It is
confined to the loop because the obligation is: a function that owes nothing may spin outside the
flagged loop, which the activation rule would reject. The rules are theorems a proof applies by
hand: nothing generates their obligations.

## Proving progress through `wp`
%%%
tag := "progress-proving-progress-through-wp"
%%%

When no run of the call diverges silently, one `wp` is enough. The function's violation and the
loop's both make the run diverge with finitely many events, so the silent divergence of the whole
run over-approximates both, and "a diverging run has infinitely many events" is one of FVM's
divergence postconditions ({ref "bases-four-divergence-postconditions" (remote := "fvm")}[FVM's
manual, "Four divergence postconditions"]). One `wp` on the big step with that postcondition
refutes both ({name LLVM2Lean.IR.noMPViol_of_wp_progress}`noMPViol_of_wp_progress` and its twin for
loops).

Total correctness, under which no run diverges
({ref "background-partial-and-total-correctness" (remote := "fvm")}[FVM's manual, "Partial and
total correctness"]), refutes them too. When the outcomes it allows are neither bad nor leaving, it
also rules out the `willreturn` violation, and
{name LLVM2Lean.IR.safeCallAt_of_wp_total}`safeCallAt_of_wp_total` gives the whole claim from that
one `wp`. {name LLVM2Lean.IR.safeCallAt_of_wp}`safeCallAt_of_wp` gives it from the progress `wp`,
with the `willreturn` obligation as a separate premise. Which route to take:

:::table +header
*
  * route
  * proves
  * for
*
  * one total-correctness `wp`
  * the whole claim
  * code that returns
*
  * one progress `wp`
  * the claim, given the `willreturn` obligation
  * servers that never return but keep emitting
*
  * the modular rule
  * no `mustprogress` violation, of a function or a loop
  * a silent spin that is allowed: a callee that relies on the excuse, or a function or a loop
    that owes nothing
:::

A spin whose only progress is a step without an event, such as an `acquire` load, is proved by none
of the three, which all rule out every silent divergence they judge, nor by any other rule: its
proof refutes the quiet divergence itself, from the claim's definition, counting the literal
reading's progress steps.

# The detector
%%%
tag := "progress-the-detector"
%%%

A `mustprogress` violation is proved, not computed, except where a cycle shows it: the interpreter
cannot run an infinite run to its end. A run that uses up the interpreter's fuel, its bound on
steps, is a `timeout`, on which nothing is claimed ({ref "semantics-the-executable-run"}[The
executable run]).

After a timeout, {name LLVM2Lean.IR.Exec.mpAfter}`Exec.mpAfter` looks for a _quiet cycle_ from the
run's last configuration, with Brent's algorithm
({ref "trace-layer-finding-a-silent-cycle" (remote := "fvm")}[FVM's manual, "Finding a silent
cycle"]): a configuration that comes back after steps that emit no event and that no reading counts
as progress, all at or above the depth of the cycle's lowest activation, which owes progress, or all
in a loop of that activation that owes it. At fixed oracles the machine is deterministic, so the
cycle repeats forever: the run is a violation under both readings, and the answer becomes `ub`.

Failing that, {name LLVM2Lean.IR.Exec.mpAfterU}`Exec.mpAfterU` searches again under the literal
reading. A hit, a cycle whose only progress the transitive reading alone counts or one in an open
loop, is a run the literal reading blames and the safety claim rules out; the answer is
`unsupported`, as for a construct outside the modelled fragment.

The detector is sound, and incomplete by design. Three kinds of violation stay a `timeout`:

-  a quiet divergence that repeats no configuration within the search's bound, such as a counter on
  `i64`, whose cycle takes 2⁶⁴ iterations, a stack that grows, or a cycle through an external call,
  whose answer advances the oracle's counter in the configuration;
-  a violation blamed on an activation below the cycle: in the chain of
  {ref "progress-violations-of-mustprogress-and-willreturn"}[Violations], the cycle runs in `h`,
  which owes nothing, and the literal reading blames `f`, two frames below; the detector judges only
  the cycle's lowest activation;
-  a `willreturn` violation, which it does not search for.

The reference interpreter of the differential test
({ref "fidelity-llubi-as-the-reference-oracle"}[The reference oracle]) does not check `mustprogress`
({ref "limits-what-llubi-does-not-check"}[What it does not check]).

*Example.* `verdictOf` runs `main` of a module text as the interpreter does, for 1,000 steps at
the zero oracles, which answer 0 everywhere, then the two searches, for at most 4,000 steps each;
`spinMain` builds a `main` that loops forever on one block.

```lean -show
namespace LLVM2LeanManual.ProofsProgress
open LLVM2Lean LLVM2Lean.IR
```

```lean
def verdictOf (src : String) : String :=
  match LLVM2Lean.Frontend.elaborateText src with
  | .error e => s!"error: {e}"
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      let h := (Exec.run {} m (Exec.callSetup m f []) FVM.Orc.zero
        (fun (_ : Unit) _ _ => ()) 1000 ()).1
      match h with
      | .done .. => "ret"
      | .stuck .. => "stuck"
      | .outOfFuel .. =>
        if (Exec.mpAfter {} m FVM.Orc.zero 4000 h).isSome then "ub"
        else if (Exec.mpAfterU {} m FVM.Orc.zero 4000 h).isSome then "unsupported"
        else "timeout"
    | _, _ => "not run"

def spinMain (attrs body : String) : String := s!"
@flag = global i32 0
define i32 @main() {attrs} \{
entry:
  br label %h
h:
{body}  br label %h
}"

/-- A counter on an integer of `w` bits, incremented at each iteration. -/
def counterBody (w : Nat) : String :=
  s!"  %i = phi i{w} [ 0, %entry ], [ %n, %h ]\n  %n = add i{w} %i, 1\n"

/-- An atomic load of the flag with ordering `ord`. -/
def atomicLoad (ord : String) : String :=
  s!"  %v = load atomic i32, ptr @flag {ord}, align 4\n"

#guard verdictOf (spinMain "" "") == "timeout"
#guard verdictOf (spinMain "mustprogress" "") == "ub"
#guard verdictOf (spinMain "mustprogress" (counterBody 8)) == "ub"
#guard verdictOf (spinMain "mustprogress" (counterBody 64)) == "timeout"
#guard verdictOf (spinMain "mustprogress" (atomicLoad "acquire")) == "timeout"
#guard verdictOf (spinMain "mustprogress" (atomicLoad "monotonic")) == "unsupported"
```

The empty loop is a `timeout` in a plain `main`, which owes nothing, and `ub` once `main` owes
progress. The `i8` counter returns to its start after 256 iterations, a cycle the search finds; the
`i64` one stays `timeout`. The `acquire` load is progress under both readings; the `monotonic` one
under the transitive reading only, hence `unsupported`. The detector never answers `ub` wrongly;
where it cannot see, it answers `timeout`. A proof of such a violation by evaluation is in
{ref "examples-a-mustprogress-proof"}[A `mustprogress` proof].

```lean -show
end LLVM2LeanManual.ProofsProgress
```

# Stack budgets
%%%
tag := "progress-stack-budgets"
%%%

How much stack a call uses is the back end's choice, so the semantics charges the stack against an
optional budget, and a run that exceeds it ends in `stackOverflow`, an outcome of kind `exhausted`
({ref "memory-the-stack-budget"}[The stack budget]).

{name LLVM2Lean.IR.SafeCallWithinAt}`SafeCallWithinAt cfg
b` is the safety claim under a budget of `b` bytes, as the cost model of `cfg` counts them, and no
run ends in `stackOverflow`: the one row of the safety claims' table that changes. `oom` stays
allowed, since the room for a new block is taken by every live block, heap blocks and globals
included, which a stack budget does not measure.

The budgeted claim follows from the unbudgeted one and a bound on the stack that the unbudgeted run
uses ({name LLVM2Lean.IR.safeCallWithinAt_of_safeCallAt}`safeCallWithinAt_of_safeCallAt`). The
bound, {name LLVM2Lean.IR.StackBound}`StackBound`, says that every configuration the unbudgeted run
reaches, and its end, has a _high-water mark_, the most stack used so far, of at most `b` bytes.
Only the charges read the budget, and on that run none takes the stack past `b`, so at every
configuration it reaches the budgeted step is the unbudgeted step: the two runs are one, and the
claim carries over.

Conversely, a run that never overflows is the unbudgeted run, so the budgeted claim gives the
unbudgeted one: it is the stronger
({ref "effects-layer-budgets-at-every-oracle" (remote := "fvm")}[FVM's manual, "Budgets at every
oracle"]).

This route is incomplete: the high-water mark survives a return, and the bound counts the start
state's, while a charge tests only the bytes in use. If a call of `f` used 100 bytes and returned
and the next call, of `g`, uses 10, `g` is safe within 50 bytes, but no bound of 50 holds from its
start state. The other route has no such limit: one total contract under the budget whose proof
shows that each charge fits. LLVMKit's `safeCallWithinAt_of_contract` takes a contract that allows
no outcome ({ref "kits-llvmkit"}[LLVMKit]), and `safeCallWithinAt_of_triple_eu` takes one that
admits `oom`, as a callee with an `alloca` must.

## The stack never runs out
%%%
tag := "progress-the-stack-never-runs-out"
%%%

Without a budget no run ends in `stackOverflow`
({name LLVM2Lean.IR.not_haltsOverflow}`not_haltsOverflow`). No step raises it, by the walk over the
semantics' definitions that proves every step terminates
({ref "from-fvm-each-frame-step-terminates"}[Each frame step terminates]). An `alloca` that finds no
room then ends only in `oom`, when no address is free for its block. This reading of LangRef's
insufficient stack has its reason in {ref "memory-the-stack-budget"}[The stack budget].

The reading keeps the unbudgeted claim honest. {name LLVM2Lean.IR.SafeCallAt}`SafeCallAt` is a claim
modulo exhaustion and says nothing about the stack a run needs, so it never asserts that LangRef's
insufficient-stack UB is absent; the budgeted claim does. A recursion that allocates at every level
forever, UB by LangRef, runs at the interpreter until its fuel runs out: the interpreter runs
without a budget, under the _named assumption_ `stack-size`, a condition on the environment that its
report lists ({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]).

## IR stack bounds and the machine stack
%%%
tag := "progress-ir-stack-bounds-and-the-machine-stack"
%%%

Under the default cost model, the IR model, a budget `b` bounds the live bytes of `alloca`s and
`byval` copies only. That bound is about the IR alone and says nothing of the compiled code's stack.
A bound on that stack needs the back end's frame sizes and the return address: the x86-64 cost model
of {name LLVM2Lean.IR.FrameCost}`FrameCost` charges them, and the frame sizes are a _stated
hypothesis_, a parameter of the claim that must match the back end's. A call to an external function
charges its `byval` copies, which are the caller's, and no frame cost: the environment's stack is
not modelled.

The case study `fact_rec`, a recursive factorial without `alloca`, shows both kinds of bound. From
an empty state, `fact(12)` is safe within 0 bytes under the IR model, since nothing it does is
charged. Under the x86-64 model, with back-end frames of 8 bytes and an 8-byte return address, each
call charges 16 bytes, so `fact(12)` is safe within 12 × 16 = 192 bytes. And `fact(2)`, which makes
two calls, is not safe within 31 bytes: its second frame push overflows. The theorems are in the
test module `LLVM2Lean.Tests.CaseStudies.F4.FactRec`.

# Coverage and readings
%%%
tag := "progress-coverage-and-readings"
%%%

The status words are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes]. The semantics
has UB only where LangRef, C17, C++ or POSIX say so, where LangRef states a guarantee that LLVM's
optimiser acts on, or where llubi's reading settles a case no pass acts on; elsewhere it gives the
standard's meaning or answers `unsupported`
({ref "coverage-exact-or-unsupported"}[Exact, or `unsupported`]), but for the named deviations
({ref "readings-deviations-that-add-undefined-behaviour"}[Deviations]).

:::table +header
*
  * construct
  * status
  * where
*
  * `mustprogress`, on a definition, a declaration or a call site
  * modelled, as a property of runs
  * {ref "progress-activations-that-owe-progress"}[Activations that owe progress]
*
  * `willreturn`
  * modelled, as a property of runs
  * {ref "progress-the-willreturn-obligation"}[The `willreturn` obligation]
*
  * `llvm.loop.mustprogress`
  * modelled; a silent spin in an open loop is undecided, which the safety claim rules out, and
    `unsupported` at the interpreter when the search finds its cycle
  * {ref "progress-loops-that-owe-progress"}[Loops that owe progress]
*
  * `llvm.sideeffect`, volatile accesses
  * modelled, as events
  * {ref "progress-what-counts-as-progress"}[What counts as progress]
*
  * atomic accesses, fences and built-ins as progress
  * modelled under both readings; undecided where they differ, which the safety claim rules out
  * {ref "progress-what-counts-as-progress"}[What counts as progress]
*
  * thread-library calls in a sequential run
  * `unsupported`
  * {ref "progress-what-counts-as-progress"}[What counts as progress]
*
  * runs the readings leave undecided
  * UB undecided, which the safety claim rules out; `timeout` or `unsupported` at the interpreter
  * {ref "progress-the-detector"}[The detector]
*
  * progress of a threaded run
  * no judgement
  * {ref "limits-no-progress-judgement-for-threads"}[No progress judgement for threads]
*
  * insufficient stack
  * modelled under a budget, never without one
  * {ref "progress-stack-budgets"}[Stack budgets]
:::

The readings of this chapter have their reasons in {ref "readings"}[Readings], but for the last:

- {ref "readings-ub-after-the-events-before-a-silent-suffix"}[UB after the events before a silent
  suffix];
- {ref "readings-atomic-spins-are-silent"}[Atomic spins are silent];
- {ref "readings-progress-through-atomics-and-built-ins"}[Progress through atomics and built-ins];
- {ref "readings-allocation-calls-and-progress"}[Allocation calls and progress];
- {ref "readings-the-two-readings-of-the-mustprogress-carve-out"}[The two readings of the
  `mustprogress` carve-out];
- {ref "readings-willreturn-inferred-past-the-carve-out"}[`willreturn` inferred past the
  carve-out];
- {ref "readings-loops-flagged-llvmloopmustprogress"}[Loops flagged `llvm.loop.mustprogress`];
- {ref "progress-the-stack-never-runs-out"}[The stack never runs out], in this chapter.
