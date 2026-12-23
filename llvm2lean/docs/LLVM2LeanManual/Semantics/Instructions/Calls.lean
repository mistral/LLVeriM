import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Calls" =>
%%%
tag := "calls"
%%%

A call is where a function's run leaves the code it is in: into another function of the module,
into a function the module only declares, or into an exception
runtime that unwinds several functions at once. LangRef leaves much of this to the target. This
chapter explains how LLVM2Lean reads `call`, `invoke`, `resume`, `landingpad` and the variable
argument intrinsics on x86-64 Linux.

Its central idea is that every callee but an intrinsic is a frame of FVM's machine
({ref "machine-layer-the-big-step-and-the-machine" (remote := "fvm")}[FVM's manual, "The big step
and the machine"]). A defined function's frame runs its body.
A declared function's frame runs no code: an _oracle_ ({ref "semantics-oracles"}[Oracles])
decides each of its steps, within what its declaration allows
({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[FVM's manual,
"Internal choices and environment answers"]). One definition then covers every function the
declaration allows. An intrinsic runs in its caller's frame
({ref "intrinsics-an-intrinsic-runs-in-its-callers-frame"}[An intrinsic runs in its caller's
frame]), and a C library function the semantics knows runs its own rules in place of the oracle
({ref "library-built-in-or-environment"}[Built in or environment]). The kinds of frame are in
{ref "semantics-the-llvm-frame"}[The LLVM frame].

Statuses and outcomes, undefined behaviour (UB) among them, are those of
{ref "semantics-runs-and-outcomes"}[Runs and outcomes]. A _named assumption_ is a fact the
semantics fixes about code outside the module
({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]); a _reading_
is the meaning it takes where LangRef states no consequence or leaves a choice open, following LLVM
where LLVM acts on a rule ({ref "readings"}[Readings of LangRef]).

```lean -show
namespace LLVM2LeanManual.Calls
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

/-- Run `main` of the module `src` at the oracles `o`: the trace's events and how the run ends, or
`none` if the module is refused or the run does not end. -/
def runMain (src : String) (o : Orc := Orc.zero) :
    Option (List Event × Except Outcome Ret) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      match runAt {} m f [] o with
      | .ret evs (r, _) => some (evs, r)
      | .div _ => none
    | _, _ => none

/-- How a run of `main` in the module `src` ends at the oracles `o`. -/
def runOutcome (src : String) (o : Orc := Orc.zero) : String :=
  match runMain src o with
  | some (_, .ok (.ret (.int _ (.val x)))) => s!"ret {x.toNat}"
  | some (_, .ok (.ret (.int _ .poison))) => "ret poison"
  | some (_, .error (.ub _)) => "ub"
  | some (_, .error (.unsupported _)) => "unsupported"
  | some (_, .error .trap) => "trap"
  | some _ => "other"
  | none => "refused or diverges"

/-- The oracles whose environment answers are `l`, then `0`. -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }
```

# A call
%%%
tag := "calls-a-call"
%%%

From its caller's side, a `call` or an `invoke` is one instruction (LangRef `c46feed`, "'`call`'
Instruction", "'`invoke`' Instruction"): the caller's frame stops at it
and continues after it, with the callee's whole run in between. The step that reaches the call,
{name LLVM2Lean.IR.beginCall}`beginCall`, resolves the callee and passes the arguments, then runs
an intrinsic at once or hands the machine the callee's frame. The caller waits at the call's
position in its basic block, `pc`, noting how the result comes back: into the call's result for a
`call`, along one of two edges for an `invoke`. The next four sections follow one call.

## Function pointers and code blocks
%%%
tag := "calls-function-pointers-and-code-blocks"
%%%

Every defined function, every declaration and every `blockaddress` is the base of a block of
memory of kind `func`, placed when the module is initialised
({ref "modules-globals-functions-and-labels-as-blocks"}[Globals, functions and labels as blocks]).
A pointer to the base of such a block designates a {name LLVM2Lean.IR.Code}`Code`: a function, a
declaration, or a basic block of a function. A function pointer thus has provenance, the block it
may reach, and an indirect call is judged by that block, as an access is.

A code block is read-only and zero bytes long, so an access of a byte or more through a function
pointer is out of bounds, a store of no byte is `unsupported`
({ref "readings-accesses-of-no-byte"}[Accesses of no byte]), and the block may share its address
with another block, as any zero-byte object may (LangRef `c46feed`, "'`alloca`' Instruction").
Whether `@f == @g` is thus settled by the placement
({ref "conversions-comparing-pointers-with-icmp"}[Comparing pointers with icmp]).

{name LLVM2Lean.IR.Callee.resolve}`Callee.resolve` finds the code an indirect call enters, or
decides the call:

- a poison callee is UB (LangRef `c46feed`, "Poison Values");
- a null callee is UB: LangRef states no consequence, but LLVM turns such a call into
  `unreachable`, a reading ({ref "readings-calls-through-a-null-pointer"}[Calls through a null
  pointer]);
- a label address, a `blockaddress`, is UB: LangRef defines one only under `indirectbr` and in a
  comparison with null (LangRef `c46feed`, "Addresses of Basic Blocks";
  {ref "operations-block-addresses-and-indirectbr"}[Label addresses and `indirectbr`]);
- a function of another calling convention than the call's is UB (LangRef `c46feed`, "'`call`'
  Instruction"); since the front end refuses taking such a function's address, only a pointer made
  from an integer or one the environment hands back reaches it;
- a pointer inside a block that is not code is UB: no pass acts on such a call, and llubi, which
  finds a callee by its address alone, reports it as UB;
- a pointer without provenance calls the code at its address, as llubi does, and is UB inside a
  block of the module that is not code
  ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
  integer]).

The others are `unsupported`: a pointer outside its block, whose address may be a function's, and
an address without provenance that no block of the module holds, where the environment may have
code, or that two code blocks share; and any address where the memory a thread sees does not show
every block, as in a module that spawns.

## A call's arguments in three passes
%%%
tag := "calls-a-calls-arguments-in-three-passes"
%%%

Three parameter attributes make a call touch memory: `dereferenceable` makes it check the bytes an
argument points to, `byval` makes it copy them into a fresh block the callee receives, and
`writable` says they are "loaded and stored back on entry to the function" (LangRef `c46feed`,
"Parameter Attributes"), a _store-back_ the semantics makes at the call.
{name LLVM2Lean.IR.evalCallArgs}`evalCallArgs` passes the arguments in three passes:

1. each argument is checked and read, left to right, against the call site's and the callee's
   attributes on its parameter, giving an {name LLVM2Lean.IR.ArgPre}`ArgPre`: a value, a copy to
   make, a store-back to write, or the reason the semantics cannot judge it;
2. each store-back's write is checked against the running functions' attributes;
3. the copies' bytes are charged to the stack budget, then the copies and the store-backs are
   written, in argument order.

What each attribute checks is in {ref "attributes-value-checks"}[Value checks],
{ref "attributes-byval-copies"}[Byval copies] and
{ref "attributes-sret-and-writable-arguments"}[Sret and writable arguments].

LangRef orders neither the arguments nor their checks. Making every read before any write keeps
that order from showing: no argument's check can see a byte that another argument's store-back
has already changed. A call that is UB has also written nothing when it stops.

An argument the semantics cannot judge is `unsupported` only after every check and write check, so
that UB the same step decides is reported rather than hidden. Two of the few exceptions, listed in
{ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB], are here: a
`byval` on one side or at another size, or an `sret` on one side or at another type, changes what
the passes read and is `unsupported` before them; and on an intrinsic call, such an argument is
`unsupported` before the intrinsic runs, whose own UB is then not judged.

One order shows anyway. A store-back writes back the bytes it read, and a read gives poison where
the running function may not read (under a `writeonly` parameter), so it may write poison. LangRef
does not order a store-back and a `byval` copy, made "between the caller and the callee". When a
store-back writes poison on a byte that a copy of the same call reads, the copy depends on the
order, and the call is `unsupported`.

## Entering a function and resuming its caller
%%%
tag := "calls-entering-a-function-and-resuming-its-caller"
%%%

A defined callee's frame starts with {name LLVM2Lean.IR.initFn}`initFn`, which:

- checks the callee's own parameter attributes on the arguments, so that the call site's and the
  definition's both hold;
- puts the function on the stack of active functions, where closing a cycle through a `norecurse`
  function is UB, LLVM's reading
  ({ref "readings-norecurse-cycles-on-the-call-stack"}[norecurse cycles on the call stack]);
- pushes the activation's record: the limits the run is under, the definition's function
  attributes _met_ with the call site's, so that both apply
  ({ref "attributes-limits-on-the-callee"}[Limits on the callee]);
- gives a new _root_ to each pointer argument whose parameter's attributes, or the function's
  `memory(...)`, need one: a tag every pointer derived from it carries, so that such a pointer is
  known to be "based on" the argument (LangRef `c46feed`, "Pointer Aliasing Rules";
  {ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]);
- pushes the memory frame ({ref "memory-frame-ownership-in-one-record"}[Memory frames]), which
  holds the `alloca`s, charged to the stack budget, binds the arguments and starts at `pc = 0`.

A call-site `norecurse` on a callee that is
not `norecurse` is `unsupported`: the stack records the attribute per function, not per call, and
dropping it would make the program more defined.

When the callee returns a value, {name LLVM2Lean.IR.fnResume}`fnResume` judges it before the caller
sees it:

- the callee's return attributes, the call site's and the call's `!range` are checked at once
  ({ref "attributes-a-calls-result-one-combined-check"}[A call's result: one combined check]);
- an argument marked `returned`, which the callee claims to return, that is not the result is UB,
  LLVM's reading, since LLVM replaces the call's result by it
  ({ref "readings-a-result-other-than-the-returned-argument"}[A result other than the returned
  argument]);
- a non-null result of a definition marked `noalias` is `unsupported`, LangRef giving it no
  consequence, also when it points into storage the caller knows, which LLVM exploits
  ({ref "readings-noalias-results-into-storage-the-caller-knows"}[noalias results into storage the
  caller knows]).

The value then becomes the call's result and the frame continues at `pc + 1`, or, after an
`invoke`, takes the normal edge.

## How a frame ends: return or unwind
%%%
tag := "calls-how-a-frame-ends-return-or-unwind"
%%%

A frame ends with a {name LLVM2Lean.IR.Ret}`Ret`: `ret v` (LangRef `c46feed`, "'`ret`'
Instruction"), or `unwind e`, an exception in flight
with payload `e`. Both end with the same checks, in {name LLVM2Lean.IR.leave}`leave` for the frame's
own `ret` or `resume`, and in `fnResume` for a frame a callee's exception passes through:

- a variadic definition that leaves a `va_list` live is UB
  ({ref "calls-variable-arguments"}[Variable arguments]);
- unwinding out of a `nounwind` function and returning from a `noreturn` function are UB
  (LangRef `c46feed`, "Function Attributes");
- the bytes written through the `dead_on_return` or `dead_on_unwind` parameters during the call
  are poisoned, and a return finalises the `initializes` ones, `unsupported` where a limit forbids
  that write ({ref "attributes-the-initializes-attribute"}[The `initializes` attribute]);
- a return of a pointer based on a parameter whose `captures` keeps its address private is UB: the
  return captures it ({ref "pointers-address-capture-on-definitions"}[Address capture]);
- the memory frame is popped, which ends exactly the blocks it holds: they become dead, not freed.

Unwinding is a frame's result, never an outcome of the run. The caller's frame receives it: an
`invoke` may enter its landing pad ({ref "calls-exceptions"}[Exceptions]), and a `call` passes it
on, which is UB if the call site is `nounwind`. So an `invoke` several frames out can catch it.

The entry function, like a thread's start routine, has no caller in the module. In a call, a
result other than the `returned` argument is UB because LLVM acts on the claim in the caller; with
no caller in the module, LangRef gives a
broken claim no consequence, so a broken `returned`, or any non-null `noalias` result, is
`unsupported`, after the exit's own checks. An exception
that unwinds out of the entry function ends the run with `trap`
({ref "calls-uncaught-exceptions-cleanups-then-trap"}[Uncaught exceptions: cleanups, then trap]).

# Calls at another type
%%%
tag := "calls-calls-at-another-type"
%%%

LangRef makes a call whose function type is not its callee's "target-specific", likely UB when the
mismatch is significant, for direct and indirect calls alike (LangRef `c46feed`, "'`call`'
Instruction"). The semantics answers such a call `unsupported`, after the call's own checks,
except in two shapes that x86-64 Linux defines
({name LLVM2Lean.IR.FnTy.knrCompatible}`FnTy.knrCompatible`); on nvptx64, the other of
{ref "modules-the-one-supported-target"}[The two targets], it makes no exception.

Both are Clang's calls through a C declaration without a prototype (K&R), such as `int f();`, which
Clang types variadic. The caller then sets `%al` to a bound on the vector registers holding
arguments, as the x86-64 System V psABI asks of any call that may reach a variadic function, whose
prologue reads it:

1. a variadic call type `(P1, …, Pn, ...)` passing exactly `n` arguments to a callee that is not
   variadic, `(P1, …, Pn)`, with the same return type and no parameter that is or holds a vector
   wider than 128 bits;
2. a variadic call type `(Q1, …, Qk, R1, …, Rm, ...)` of a variadic callee `(Q1, …, Qk, ...)`, with
   the same return type; the `R` arguments are the callee's variable arguments.

In both shapes each argument travels where the callee reads it: the first adds only `%al`, which
a callee that is not variadic ignores, and the second is a variadic call at the callee's own type.
{name LLVM2Lean.IR.Call.knrOk}`Call.knrOk` adds the call site's conditions: the C convention, an
x86-64 module, no `musttail`, and a call well formed at its own type.

x86-64 Linux defines no other shape. A call that is not variadic leaves `%al` unset, and a vector
wider than 128 bits goes in a vector register only in a call that is not variadic. An extra
argument in the first shape is UB in C (ISO/IEC 9899:2018, 6.5.2.2p6), but LangRef does not carry
C's rule for call expressions into IR and leaves the mismatch to the target, so the semantics
answers it `unsupported`, not UB.

The front end keeps a direct K&R call direct, unless its callee is a built-in, at its callee's type,
and makes any other direct call at another type indirect, for the same check. A K&R shape into a
built-in C library function is `unsupported`, for the reason
{ref "library-built-in-c-library-functions"}[Built-in C library functions] gives.

In this example, `main` calls `@f` through a variadic call type, with one argument, then two:

```lean
def knr (args : String) : String := s!"
define i32 @f(i32 %x) \{
  ret i32 %x
}
define i32 @main() \{
  %r = call i32 (i32, ...) @f({args})
  ret i32 %r
}"
#guard runOutcome (knr "i32 5") == "ret 5"
#guard runOutcome (knr "i32 5, i32 6") == "unsupported"
```

The second call passes an argument `@f` has no parameter for.

# Tail calls
%%%
tag := "calls-tail-calls"
%%%

A `tail` or `musttail` marker promises that "the callee does not access any value derived from the
caller's stack frame, which is torn down before the callee runs. That covers allocas, `va_args`,
and byval arguments" (LangRef `c46feed`, "'`call`' Instruction"). The caller resumes in its frame
after the call, so the semantics hides its memory frame and the `byval` copies it received rather
than tearing them down: {name LLVM2Lean.IR.hideFrame}`hideFrame` hides its `alloca`s, variable
argument areas and received `byval` copies while the callee runs, and reveals them when it ends.

An access to a hidden block is judged as one to a torn-down stack frame. A store is UB, a store
to a stack object outside its lifetime (LangRef `c46feed`, "Object Lifetime"). A load is UB or
`unsupported`:

- from one of the caller's `alloca`s, when the call passes no `byval` argument: UB, LLVM's
  reading ({ref "readings-tail-callees-reading-the-callers-alloca"}[Tail callees reading the
  caller's alloca]);
- from any other hidden block: `unsupported` ({name LLVM2Lean.IR.Mem.hiddenRead}`Mem.hiddenRead`),
  since the promise would make it UB, the rule for dead objects poison, and LangRef states no
  consequence ({ref "readings-loads-from-a-frame-a-tail-call-hides"}[Loads from a memory frame a
  tail call hides]).

The first case is where LLVM acts on the promise: its alias analysis answers that a `tail` or
`musttail` call passing no `byval` argument does not access the caller's `alloca`s, and dead store
elimination may then delete the caller's store the callee would read. It does so whatever the
access, so a volatile load or store there is judged as the plain one; to any other hidden block a
volatile access is outside the module's memory and `unsupported`
({ref "memory-volatile-accesses"}[Volatile accesses]). The two readings give LLVM's
evidence for both cases. Both are judged after every rule that decides UB without the hide, so a
load from a freed block stays UB. An access of no byte to a hidden block, a store included, is
`unsupported` after those rules, a limit: LLVM's code reads it as defined
({ref "readings-accesses-of-no-byte"}[Accesses of no byte]).

The hide covers the callee's run only. The call's own `byval` copies are made before it, so a
caller may pass its own `alloca` as a `byval` argument of a `tail` call. A `tail` memory intrinsic
and a `tail` `va_start`'s write of its tag run in the caller's frame with all of these hidden,
under the same rules. The environment never writes a hidden block. The front end refuses a
`musttail` call that forwards its caller's variable arguments (`...`).

# External calls are environment frames
%%%
tag := "calls-external-calls-are-environment-frames"
%%%

A declaration is a contract, not code: its type and attributes say what any function linked in its
place may do. LLVM2Lean therefore runs a call to a declaration as an _environment frame_, FVM's
frame whose steps read the environment oracle
({ref "effects-layer-environment-frames" (remote := "fvm")}[FVM's manual, "Environment frames"]),
so a proof about the caller holds for whatever is linked, if it honours the contract. Built-in C
library functions and the C++ runtime's and thread library's run their own rules in it; another
name of the C standard library is `unsupported`, its contract being the
standard's, not its declaration's ({ref "library-built-in-or-environment"}[Built in or
environment]).

The frame's attributes are the declaration's met with the call site's, so the environment keeps
only the behaviours both allow. An _environment answer_ is a natural number, the oracle's next
one. An _environment step_, one step of such a frame, reads its answers in this order:

1. one answer per byte of each block the environment can reach, its candidate blocks, whatever
   the attributes: 0 keeps the byte, any other writes it where the callee may write
   ({ref "calls-what-an-external-call-does-to-memory"}[What an external call does to memory]);
2. one answer per candidate heap block: 0 keeps the block, any other frees it where the callee may
   write and is not `nofree`;
3. one answer for the action;
4. the answers the action needs: a returned value's
   ({ref "calls-values-the-environment-hands-back"}[Values the environment hands back]), an exit's
   status, or a callback's target and arguments.

(An `allockind("alloc")` external first reads, at its first step, whether its allocation is
elided, and the C++ exception objects it reaches, caught, escaped or passed, get one answer per
byte of their thrown value after the frees.) The action answer
`k` names an action by `k mod 6`: 0 `ret`, 1 `unwind`, 2 `exit`, 3 `abort`, 4 `spin`, 5 `callback`
({ref "effects-layer-environment-actions" (remote := "fvm")}[FVM's manual, "Environment
actions"]). {name LLVM2Lean.IR.FnAttrs.envAllowed}`FnAttrs.envAllowed` gives the actions the
attributes leave:

:::table +header
*
  * action
  * what the external does
  * removed by
*
  * `ret`
  * returns a value
  * `noreturn`
*
  * `unwind`
  * unwinds out of the call (`unsupported` today)
  * `nounwind`
*
  * `exit`, `abort`, `spin`
  * ends the program with a status, aborts it, runs forever
  * `willreturn`
*
  * `callback`
  * calls a function of the module
  * `nocallback`, or no function to call
:::

An action the attributes remove falls back to `ret`, else `abort`, else `unwind`
({name LLVM2Lean.IR.FnAttrs.envFallback}`FnAttrs.envFallback`), so that every answer decodes to an
allowed action. Only a `noreturn willreturn nounwind`
external can end in no way, since a callback must come back into it: its call is UB whatever the
answers, which rests on a named assumption
({ref "calls-no-non-local-jumps-from-the-environment"}[No non-local jumps from the environment]).

At the zero oracles every answer is 0: the external writes and frees nothing and returns zero or
null, or a value its return attributes allow when they exclude zero; under `noreturn` it aborts, or,
under `noreturn willreturn`, unwinds, which is `unsupported`. A return emits an `extCall` event with
the arguments and the result, unless `memory(...)` excludes every write: a function that writes
nothing can do no input or output, which LLVM models as writes
({ref "progress-what-counts-as-progress"}[What counts as progress]). Why the answers sit where they
do is in {ref "semantics-environment-answers-and-their-positions"}[Environment answers and their
positions].

LLVM's environment frame is FVM's environment model with LLVM's choices filled in
({ref "effects-layer-the-environment-model" (remote := "fvm")}[FVM's manual, "The environment
model"]). {name LLVM2Lean.IR.EnvFrame.step_eq_envModel}`EnvFrame.step_eq_envModel` proves its step
the model's, and a second theorem its resumption, so the model's theorems about its action
decoder, total and onto the allowed actions, hold for it.

## Values the environment hands back
%%%
tag := "calls-values-the-environment-hands-back"
%%%

A `ret` answer is followed by the answers that decode the returned value
({name LLVM2Lean.IR.envResult}`envResult`); an integer takes two, its bits and then whether it is
poison. A callback's arguments decode in the same way ({name LLVM2Lean.IR.envVal}`envVal`), onto
the values the attributes allow.

Without `noundef` the value may be poison, and LangRef makes poison a value that breaks `range`,
`nonnull`, `align` or `nofpclass`. With `noundef` such a value would be UB, so the environment
answers only values that keep them. `dereferenceable`, whose breach is UB either way, binds it
always.

A pointer is null, a pointer into a block that has escaped or that a live environment frame holds,
or a pointer into a fresh block the environment owns. A `noalias` result may alias no pointer the
caller can reach, so it is an allocator's: null, a fresh, unescaped, writable block of at least the
bytes `allocsize` names, or, without `noundef` and outside `allockind("alloc")`, poison. A
`noalias` written only at the call site binds the same way, as LLVM reads it from either side: null
or a fresh, unescaped block of exactly the larger `dereferenceable` or `dereferenceable_or_null` of
the two sides, holding data the environment chooses, as a function returning new storage it has
filled would; without either size, a non-null result is `unsupported`. The call site's other return
attributes stay claims its caller checks.

Some results are `unsupported`: an aggregate or a vector, a pointer of an address space other than
0, which only nvptx64 has, a non-null result of a function whose `allockind` names `realloc`, and a
return from one whose `allockind` names `free` given a non-null pointer. What such a function does
to the block it is given is not modelled.

The environment frame decides no UB of its own, apart from a declaration whose attributes allow no
value at all, or no way to end: every value it produces is one the declaration promises. The call
site's own return attributes stay the module's obligations: a call-site `noundef` on a poison
result is UB.

# What an external call does to memory
%%%
tag := "calls-what-an-external-call-does-to-memory"
%%%

Each environment step first lets the environment's reach grow
({ref "calls-escape-what-the-environment-can-reach"}[Escape: what the environment can reach]), then
applies the environment's answers to memory: {name LLVM2Lean.IR.Mem.envApply}`Mem.envApply` reads
one answer per byte of every _candidate block_, in block and offset order. A candidate block is a
live block the environment can reach: one that has escaped, or a _scanned_ block, a pointer
argument's block or one a live environment frame holds. Hidden and read-only blocks are not
candidate blocks, nor are C++ exception objects, whose header only the runtime writes.

An answer takes effect only where the callee may write: an argument's block under
`memory(argmem: write)`, unless its parameter is `readonly` or `readnone`, and, under
`other: write`, a candidate block that has escaped or that a live environment frame holds for
writing.
Answer `k + 1` with an even `k` writes the data byte `k / 2`, some bits poison as `k / 512` says;
with an odd `k`, one byte of a pointer into a block that has escaped or that a live environment
frame holds, and poison for any other block, so the environment cannot forge provenance
({name LLVM2Lean.IR.Mem.envFrag}`Mem.envFrag`). The answers read for a C++ exception's thrown
value, after the frees, decode the same way. A callee may store a pointer whose provenance it does
not capture where the pointer outlives the call, but may not access through it once it has returned
(LangRef `c46feed`, "Pointer Capture"). So the bytes of a pointer into a held block carry the roots
of the frames that hold it, and the module's access through such a copy after one of those frames
has returned is UB ({ref "calls-pointers-the-environment-holds"}[Pointers the environment holds]).
A free answer takes effect where the environment may write and the call is not `nofree`.

Which answers are read depends on the candidate blocks, which stored pointers decide, not on their
data bytes, nor on the call's `memory(...)`, `readonly` or `nofree`, which only decide which
answers take effect. Two programs that differ only in these attributes read the environment at the
same positions, as a refinement between them needs
({ref "choice-layer-two-oracles-in-a-refinement" (remote := "fvm")}[FVM's manual, "Two oracles in a
refinement"]). An inferred `captures` differs: it changes what escapes, and so the candidate blocks
of later steps.

{name LLVM2Lean.IR.Mem.envCall_private}`Mem.envCall_private` is the law a proof about the caller's
private memory uses. Take a set of blocks that contains the blocks already escaped, every static
block (the globals, constants and functions of the module and of the environment), the blocks the
step escapes first (those the environment reaches directly) and what the scanned blocks point to,
and every block a pointer stored in one of its blocks points to; a stored pointer the escape does
not follow does not count (next section). Through one step, its escape included, at every answer, a
block outside that set, that is not an argument and not held for writing, keeps its bytes and its
metadata. The law covers one step: between two steps a callback may run the module's code
({ref "calls-callbacks"}[Callbacks]).

In this example, `main` passes `%a` to an external `@f` and keeps `%b`; the answer 15 is `k + 1`
for `k = 14`, the data byte 7:

```lean
def argVsPrivate : String := "
declare void @f(ptr)
define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a, align 4
  store i32 2, ptr %b, align 4
  call void @f(ptr %a)
  %x = load i32, ptr %a, align 4
  %y = load i32, ptr %b, align 4
  %s = mul i32 %x, 100
  %r = add i32 %s, %y
  ret i32 %r
}"
#guard runOutcome argVsPrivate == "ret 102"
#guard runOutcome argVsPrivate (envOrc [15, 0, 0, 0, 0]) == "ret 702"
```

`%a` is the only candidate block, since `%b` has not escaped and is not an argument: its four
bytes read the first four answers, and the fifth, 0, is the action `ret`. Whatever the answers,
`%b` keeps 2.

What the environment does happens inside the module's running functions, whose attributes
judge it ({ref "attributes-environment-steps-judged-by-live-activations"}[Environment
steps judged by live activations]). In this example, `@g` promises with `readonly` not to write
through `%q`, and passes it to an external that may write its argument:

```lean
def readonlyArg : String := "
declare void @f(ptr) memory(argmem: readwrite)
define void @g(ptr readonly %q) {
  call void @f(ptr %q)
  ret void
}
define i32 @main() {
  %a = alloca i8, align 1
  call void @g(ptr %a)
  ret i32 0
}"
#guard runOutcome readonlyArg == "ret 0"
#guard runOutcome readonlyArg (envOrc [15]) == "ub"
```

The answer 15 writes `%a`'s byte through the pointer `@g` gave, which `@g`'s `readonly` forbids:
the UB is the module's, raised at the environment's step.

The environment writes memory only at its own steps; between two of them, memory changes only by
the module's steps. A library that starts a thread of its own, which writes a block the module gave
it after the call has returned, breaks this. The semantics assumes no external code does: the
named assumption `external-threads`
({ref "threads-threads-started-outside-the-module"}[Threads started outside the module]). In this
example, `@start_worker` stands for such a library: its worker stores 1 to `@flag` some time later,
and the compiled program may return 1. The semantics returns 0 whatever the environment answers,
since no environment step runs while `main` polls:

```lean
def worker : String := "
@flag = global i32 0, align 4
declare void @start_worker(ptr)
define i32 @main() {
entry:
  call void @start_worker(ptr @flag)
  store atomic i32 0, ptr @flag monotonic, align 4
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %cont ]
  %v = load atomic i32, ptr @flag monotonic, align 4
  %z = icmp eq i32 %v, 0
  br i1 %z, label %cont, label %seen
cont:
  %i1 = add i32 %i, 1
  %done = icmp eq i32 %i1, 100
  br i1 %done, label %unseen, label %loop
seen:
  ret i32 1
unseen:
  ret i32 0
}"
#guard runOutcome worker == "ret 0"
#guard runOutcome worker (envOrc [3, 0, 0, 0, 0]) == "ret 0"
#guard runOutcome (worker.replace "  store atomic i32 0, ptr @flag monotonic, align 4\n" "")
  (envOrc [3, 0, 0, 0, 0]) == "ret 1"
```

The answer 3 writes 1 to `@flag`'s first byte at the call's step, which `main` sees only when it
does not clear the flag first.

## Escape: what the environment can reach
%%%
tag := "calls-escape-what-the-environment-can-reach"
%%%

Each block has an escaped flag, which stays set: the environment may keep a pointer after the call.
{name LLVM2Lean.IR.Mem.envEscape}`Mem.envEscape` sets it first on the blocks the environment
reaches directly, _the blocks the step escapes first_:

- the blocks it can name ({ref "calls-blocks-the-environment-can-name"}[Blocks the environment
  can name]);
- at the call's first step, the blocks of the pointer arguments it may capture, all but those whose
  `captures` excludes the provenance (`none`, `address`, `address_is_null`), and the functions
  whose address it may keep;
- the blocks the thrown values of the C++ exceptions being handled point to.

It then closes them under "holds a pointer into", since the environment can load any pointer
stored in a block it holds, at every step: the module may have stored new pointers since the last.

A `captures(none)` argument's block does not escape, but it is scanned: `captures` restricts the
argument, not the pointers stored in its block, which escape (LangRef `c46feed`, "Pointer
Capture"). Pointers are followed through memory, not through integers: `ptrtoint` makes its block
escape when it runs, since it captures the provenance, and `ptrtoaddr` makes nothing escape.

The closure stops at a copy the environment may not use for good, as the pointer's roots record
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]): a pointer
based on a parameter that does not capture provenance, an environment frame's argument or a module
function's `captures(none)` or `captures(address…)` parameter, once that activation has ended, or
on a live environment frame's argument, whose frame holds the block anyway. LangRef lets such a
copy outlive the call, unusable once the function has returned (LangRef `c46feed`, "Pointer
Capture"), so whoever stored it, it does not make its block escape for good. The closure follows a
copy based on a live module activation's parameter, whose block then escapes for good, an
over-approximation, and a `captures(read_provenance)` copy, which still allows reads; a pointer
into the null block reaches nothing.

The escaped set bounds what unknown code can write, and exact reachability at each step is the most
precise bound that stays sound. {name LLVM2Lean.IR.Mem.envEscape_subset}`Mem.envEscape_subset` shows
that the escaped set lies within every set of the kind the law of
{name LLVM2Lean.IR.Mem.envCall_private}`Mem.envCall_private` takes. A block whose address is stored
only in private memory, or nowhere, never escapes, nor does one whose stored copies are all pointers
the closure stops at.

Two laws follow such a block through a call given it without capturing it. While the call runs,
its frame holds the block and the environment may store copies of its address. Across one of its
steps, if the closure stops at every stored copy before it, the block stays unescaped and every copy
the closure would follow is a pointer byte with no root that the step wrote
({name LLVM2Lean.IR.Mem.envCall_held}`Mem.envCall_held`). The step then gives these the holding
frames' roots, which the closure stops at, and every such copy inside its block gets them
({name LLVM2Lean.IR.Mem.envCall_held_marked}`Mem.envCall_held_marked`). At a later step that does
not capture the block and in which no live environment frame holds it, the block stays unescaped,
the closure still stops at every stored copy, and the block keeps its bytes and metadata unless it
is an argument
({name LLVM2Lean.IR.Mem.envCall_unreachable}`Mem.envCall_unreachable`). The second law also
covers copies a module function stored through a parameter that does not capture provenance, once
that function has returned.

## Pointers the environment holds
%%%
tag := "calls-pointers-the-environment-holds"
%%%

Escape is about blocks, but under `noalias` or `readonly` LangRef judges an access by the pointer
it goes through, by what that pointer is "based on" (LangRef `c46feed`, "Pointer Aliasing Rules"):
a write through a pointer based on a `readonly` parameter is UB, the same write through another
pointer is not. So the state also keeps the pointers that reached the environment, with the roots
each is based on: the arguments it may capture, the pointers it could load, the results of
callbacks and of `ptrtoint`. They are kept across calls when the external may write, since it may
have stored them. An environment access is judged through the pointers it holds to the block and
may still use.

An argument that does not escape is held only while its call runs
({name LLVM2Lean.IR.envHold}`envHold`). When the frame returns, the hold is released, and the
module's access through a pointer the environment derived from it is then UB, whoever stored that
pointer: a function that does not capture a pointer may not use it after it returns (LangRef
`c46feed`, "Pointer Capture"). The environment, judged as legal LLVM code, may keep such a copy,
or be handed it back as an argument, but never accesses through it after the return, nor through a
copy of a module function's argument whose `captures` rights ended there
({name LLVM2Lean.IR.heldUsable}`heldUsable`). Judging it otherwise would make undefined a module
that every legal environment runs defined. A write or a free that only such a copy would allow is a
step no legal environment takes, and is `unsupported`.

## Blocks the environment can name
%%%
tag := "calls-blocks-the-environment-can-name"
%%%

The environment can name ({name LLVM2Lean.IR.Addrs.named}`Addrs.named`) the null block, the
declarations, and the globals and functions another object file can link to: those whose linkage
is not `internal` or `private`, and the local ones that `@llvm.used`, `@llvm.compiler.used`, or an
alias or ifunc of another linkage names. These blocks escape at every environment step. A local
global or function escapes only once its address reaches the environment. A symbol another file can
link to is reachable by unknown code without the module ever passing its address
({ref "modules-linkage-and-preemption"}[Linkage and preemption]).

## The environment's approximate root sets
%%%
tag := "calls-the-environments-approximate-root-sets"
%%%

Each pointer the environment holds carries a _root set_, the parameters of running functions it is
based on, and the semantics does not know which pointers the environment really kept. It surely
holds a pointer a live environment frame received as an argument, one that stands for an escaped
block, and one it loads at this step from a block the step may read
({name LLVM2Lean.IR.StG.envMayLoad}`StG.envMayLoad`): under `argmem`, an argument's block through
a parameter neither `readnone` nor `writeonly`; under other memory, the escaped blocks, those it
can name, those another live environment frame holds through a parameter that reads, and the
blocks a pointer stored in these leads to, not an argument's block for being one. A step whose
`inaccessiblemem` right reads, memory no access of the module reaches, also surely holds a pointer
that an earlier step allowed to write that memory surely got: some environment the declarations
allow keeps it there and loads it back ({name LLVM2Lean.IR.StG.keepGot}`StG.keepGot`). Under
`write` it cannot load it back: "reading the location prior to writing it results in a poison
value" (LangRef `c46feed`, "Function Attributes", `memory`). It may or may not hold any other
pointer kept from an earlier step, and a pointer it made itself
stands for any of those it holds to that block.

An environment access is UB only through the root sets of pointers the environment surely holds.
When the uncertain ones would change the outcome, or what a live activation's record tracks for
its `noalias` or `initializes` parameters, the access is `unsupported`, after every rule the sure
ones break has been judged UB. So is a write through the sure ones when one is based on a live
activation's `initializes` parameter and another is not, over a byte of its ranges not yet marked:
whether the write marks it depends on the pointer the environment used. An outcome only the
approximation decides is not LangRef's.

# Callbacks
%%%
tag := "calls-callbacks"
%%%

A callback is how an external function calls the module: `qsort` calling its comparison function,
an event loop calling a handler. The machine pushes a real frame of the module's function for it,
on top of the environment frame, which resumes when the callback returns
({name LLVM2Lean.IR.EnvFrame.resume}`EnvFrame.resume`). The callback's events, memory effects and
UB are the module's own.

## Environment actions and callbacks
%%%
tag := "calls-environment-actions-and-callbacks"
%%%

A `callback` action calls one of the targets {name LLVM2Lean.IR.exportedFns}`exportedFns` lists: the
defined functions the environment can name, those whose address has escaped, and those a live
environment frame holds. Only the frame's own `nocallback`, or an empty list, removes the action.
Its arguments are environment values; its result escapes. A callback that closes a cycle through a
`norecurse` function is UB, as a call in the module is.

A callback may break the external's own attributes, and the breach would be judged as the module's
UB. Where the semantics can only judge this in advance, on the callee's declaration, a callback
that does not surely fit is `unsupported`; leaving it out would drop the behaviours of a callee
declared with more than it does:

- a callee whose declaration does not fit the external's `memory(...)` or `willreturn`
  ({name LLVM2Lean.IR.callbackFits}`callbackFits`): the semantics does not judge a callback's
  accesses against the external's `memory(...)` at each step, and an endless callback cannot be
  stopped at a step;
- a callee that may access memory, during a call that passes a non-null pointer to a parameter
  marked `noalias`, `readonly`, `readnone` or `nofree`, which the callee's accesses could break;
- a callee with a `byval` parameter, whose copy the environment, as the caller, would make;
- an exception that unwinds out of a callback into the environment, and a callback whose result
  breaks its callee's `returned` or `noalias` claim, which the environment has no rule for.

## Callbacks within the declared attributes
%%%
tag := "calls-callbacks-within-the-declared-attributes"
%%%

An external function is assumed to keep its declared attributes while its callbacks run: the
named assumption `callbacks-within-attributes`. While the call runs, its limits act as an
activation's record ({name LLVM2Lean.IR.ExtLimits}`ExtLimits`), judged at each step of its
callbacks, and a step that breaks one is `cut`:

- under the external's `norecurse`, a second call of the external from inside its callbacks; the
  functions active on the stack are left out of the targets, since calling one would recurse
  through the external;
- under `nofree`, a free of a block that existed when the call began;
- under a `nofreeobj` parameter, a free of its argument's object;
- under `nosync`, an atomic access or fence that may synchronise, its ordering stronger than
  `monotonic` and its scope wider than the thread; an external call the callback makes is read as
  `nosync` too.

A cut, not UB, because the module broke nothing: the external called it in a way its own declaration
rules out. A cut rather than `unsupported`, as for `memory(...)`, because these limits are judged at
the step that breaks them. The assumption is reported for a module that declares an external that
may call back under one of these limits.

The `nosync` cut needs a module that may run another thread
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]), as every module
that declares such an external does; in any other there is no thread to synchronise with, and
nothing happens. In a module that may run another thread, outside a callback, an atomic access or
fence that may synchronise while a `nosync` activation is live is `unsupported`, after the step's
UB, at the end of the thread's step in a module that spawns
({name LLVM2Lean.IR.nosyncLate}`nosyncLate`). So is a mutex, condition variable or guard call that
may synchronise under `nosync`, in a callback or not ({name LLVM2Lean.IR.syncPending}`syncPending`).

A second named assumption, `cxx-main-not-called`, keeps an active `norecurse` function `main` out
of the callback targets, since C++ forbids using `main` (ISO/IEC 14882:2020, \[basic.start.main\]).
Without it, a callback into `main` while it runs would close a `norecurse` cycle, UB no C++ program
can reach. It is reported for a module that defines a `norecurse` `main` and declares an external
that may call back.

## No non-local jumps from the environment
%%%
tag := "calls-no-non-local-jumps-from-the-environment"
%%%

The named assumption `no-nonlocal-jump`, reported for every module that declares an external the
environment runs, says that an external returns, unwinds, exits, aborts, runs forever or calls
back, and never jumps into an outer frame, as a `longjmp` past the module's functions would. The
UB of a call to a `noreturn willreturn nounwind` external rests on it: with a non-local jump, such
a call could end. A call into a declaration that may return twice (`returns_twice` on the
declaration or the call site) is `unsupported`: with no non-local jump, the second return could not
happen.

# Variable arguments
%%%
tag := "calls-variable-arguments"
%%%

LangRef leaves the `va_list` to the target (LangRef `c46feed`, "Variable Argument Handling
Intrinsics"), and on x86-64 Clang does not use LangRef's `va_arg` instruction (LangRef `c46feed`,
"'`va_arg`' Instruction"): it lowers C's
`va_arg` to loads through a 24-byte tag,
`{ i32 gp_offset, i32 fp_offset, ptr overflow_arg_area, ptr reg_save_area }`, as the x86-64 System V
psABI defines it, so the semantics lays the extra arguments out as the psABI does. On entry,
{name LLVM2Lean.IR.vaInit}`vaInit` records their layout ({name LLVM2Lean.IR.vaLayout}`vaLayout`):
which go in registers, which on the stack.

The first `va_start` ({name LLVM2Lean.IR.vaStartExec}`vaStartExec`) makes two blocks in the memory
frame: the register save area, 176 bytes, and the overflow area. They end with it, since a
`va_list` may not outlive its function. Every byte no argument fills is poison, so a read past the
arguments shows.

`va_start` writes the tag, `va_copy` copies its 24 bytes, and `va_end` must find it live in its own
activation and ends it. Starting or copying onto a live tag, ending one that is not live, and
leaving a variadic definition with a tag live are UB (ISO/IEC 9899:2018, 7.16.1): these are C's
rules, since LangRef says each intrinsic "works just like" the C macro of its name. A call at
another type has no such sentence, which is why C's rule on extra arguments does not make a K&R
mismatch UB.

Some cases are `unsupported` at the first `va_start`, after its UB:

- an extra argument with no fixed layout: only `i32`, `i64`, `i128`, pointers of address space 0,
  `float`, `double`, `fp128` and `byval` pointers have one, and an `i1`, `i8` or `i16` has none,
  whatever its attributes;
- a variadic definition entered without a call instruction, called back by the environment or
  started by the run itself, whose extra arguments no call laid out;
- a first `va_start` after an `llvm.stacksave` in the frame, since a later restore to it would end
  areas the hardware keeps;
- a fixed parameter that is a vector, an aggregate or a byte type, or is marked `nest`,
  `swiftself` or `swiftasync`, whose registers are not the argument registers;
- `va_copy` in a function that is not variadic.

The front end refuses the `va_arg` instruction, and a variadic definition, or a call of these
intrinsics, in a function whose convention is not C or `x86_64_sysvcc`, whose `va_list` LLVM lays
out otherwise. It refuses `va_start` and `va_copy` in a module that declares `pthread_create`
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]): the semantics
looks for live tags in the running thread only, and would miss one another thread made.

In this example, `@second` reads its first extra argument from the register save area, as Clang's
code for `va_arg(ap, int)` does when a register is left:

```lean
def second (extra : String) : String := s!"
%struct.__va_list_tag = type \{ i32, i32, ptr, ptr }
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
define i32 @second(i32 %n, ...) \{
  %ap = alloca %struct.__va_list_tag, align 16
  call void @llvm.va_start.p0(ptr %ap)
  %gp = load i32, ptr %ap, align 16
  %rsa.p = getelementptr inbounds i8, ptr %ap, i64 16
  %rsa = load ptr, ptr %rsa.p, align 8
  %off = zext i32 %gp to i64
  %arg = getelementptr inbounds i8, ptr %rsa, i64 %off
  %v = load i32, ptr %arg, align 8
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %v
}
define i32 @main() \{
  %r = call i32 (i32, ...) @second(i32 1{extra})
  ret i32 %r
}"
def noVaEnd (src : String) : String :=
  src.replace "  call void @llvm.va_end.p0(ptr %ap)\n" ""
#guard runOutcome (second ", i32 42") == "ret 42"
#guard runOutcome (second "") == "ret poison"
#guard runOutcome (noVaEnd (second ", i32 42")) == "ub"
```

The fixed argument takes the first register, so `gp_offset` is 8 and the four bytes at offset 8
hold 42; with no extra argument they are poison. Without `va_end`, the return leaves a tag live.

# Exceptions
%%%
tag := "calls-exceptions"
%%%

LLVM2Lean models the part of the Itanium C++ ABI that Clang emits for `throw` and `catch` on
Linux. When an `invoke`'s callee unwinds,
{name LLVM2Lean.IR.padFor}`padFor` asks whether the landing pad of the unwind edge handles the
exception ({name LLVM2Lean.IR.Eh.landing?}`Eh.landing?`): the first clause that matches is entered
with its selector, else a `cleanup` pad with selector 0, and otherwise unwinding goes on past the
frame (LangRef `c46feed`, "'`landingpad`' Instruction"). The pad receives the payload
`{ ptr, i32 }`, the exception object and the selector, as the value of its `landingpad`.

The selector of `catch ptr null`, C++'s `catch (...)`, is 1, and that of `catch ptr @g` is `g + 2`,
`g` being the type-information global's index in the module; `llvm.eh.typeid.for(@g)` returns the
same number. LangRef's "Exception Handling Intrinsics" defers these intrinsics to LLVM's Exception
Handling document, outside the pinned text. Clang's code compares a selector only with
`llvm.eh.typeid.for` of a type, so a numbering for the whole module serves it.

`resume` re-raises an exception (LangRef `c46feed`, "'`resume`' Instruction"): its frame ends by
unwinding with the payload, which is UB unless
the payload's object is a live, thrown exception. The personality function (LangRef `c46feed`,
"Personality Function") must be `__gxx_personality_v0`, Clang's for C++ on Linux. The front end
refuses the rest: Windows exception handling, `filter` clauses, a catch clause neither null nor a
global, a landing pad of another type than `{ ptr, i32 }`, `callbr`, and any other personality.

In this example, `@thrower` throws an `int` and `main` invokes it. The pad either catches
everything and returns 3, or is a cleanup that resumes:

```lean
def eh (pad : String) : String := s!"
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
declare i32 @__gxx_personality_v0(...)
define i32 @thrower(i32 %n) \{
  %p = call ptr @__cxa_allocate_exception(i64 4)
  store i32 %n, ptr %p, align 16
  call void @__cxa_throw(ptr %p, ptr @_ZTIi, ptr null)
  unreachable
}
define i32 @main() personality ptr @__gxx_personality_v0 \{
  %r = invoke i32 @thrower(i32 7) to label %ok unwind label %lp
ok:
  ret i32 %r
lp:
{pad}
}"
def catchAll : String := "  %e = landingpad { ptr, i32 } catch ptr null
  %obj = extractvalue { ptr, i32 } %e, 0
  %x = call ptr @__cxa_begin_catch(ptr %obj)
  call void @__cxa_end_catch()
  ret i32 3"
def cleanupOnly : String := "  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e"
#guard runOutcome (eh catchAll) == "ret 3"
#guard runOutcome (eh cleanupOnly) == "trap"
```

`@thrower` never returns, so 3 can come only from the pad. The cleanup pad runs and resumes, and
the exception unwinds out of `main`, which ends the run with `trap`.

# The C++ exception runtime
%%%
tag := "calls-the-c-exception-runtime"
%%%

The functions of the Itanium runtime that Clang calls run rules of their own in their call's frame
({name LLVM2Lean.IR.Eh.Fn}`Eh.Fn`): `__cxa_allocate_exception`, `__cxa_free_exception`,
`__cxa_throw`, `__cxa_begin_catch`, `__cxa_end_catch` and `__cxa_get_exception_ptr`, at their exact
prototypes. `__cxa_rethrow` is not modelled, so it is `unsupported`. Catching needs the thrown
type, which the real runtime keeps in a header before the thrown object. The semantics does the
same with one heap block of an allocation family of its own, so that the header is reachable from
the thrown value:

:::table +header
*
  * offset
  * holds
*
  * 0
  * the type information
*
  * 8
  * the destructor
*
  * 16
  * the pointer the handler binds
*
  * 32
  * the thrown value, where `__cxa_allocate_exception` points
:::

The order, a header and then the value, is the ABI's. Freeing the pointer the allocation returned is
UB, since it is not the start of a block. Freeing the block's start is `unsupported`: the ABI does
not say how `__cxa_allocate_exception` allocates, so whether `free` or `operator delete` may release
it is open. `__cxa_throw` of anything but a live exception object is UB, and so are a second throw
of one object and `__cxa_free_exception` of a thrown one.

The exceptions being handled form a stack: `__cxa_begin_catch` pushes one, `__cxa_end_catch` pops
and frees it. Ending one with a destructor is `unsupported`, since running it would need a call
back into the module; so is beginning to catch one already caught.

A catch clause matches by type. The exact type, `catch (...)` and a pointer caught at its own type
are modelled; a match that needs the class hierarchy, a pointer conversion or a pointer to member
is `unsupported`, never a wrong answer, and the search stops at it. `__cxa_atexit` and exit
processing are in {ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends
of the program].

## Uncaught exceptions: cleanups, then `trap`
%%%
tag := "calls-uncaught-exceptions-cleanups-then-trap"
%%%

Unwinding goes in one phase: it enters each cleanup pad on its way out, and an exception no handler
catches ends the run with `trap` when it unwinds out of the entry function or a thread's start
routine. Out of a callback into the environment it is `unsupported`.

The native runtime searches for a handler first, and when there is none it calls `std::terminate`
without running the cleanups. C++ leaves it to the implementation whether the stack is unwound
first (ISO/IEC 14882:2020, \[except.handle\]/9). One phase needs no search over frames the machine
has not unwound yet.

The two differ only by the cleanups. One that ends the program, runs forever or does not `resume`
decides how the run ends. Otherwise both terminate, and the semantics' run also carries the
cleanups' events, which a claim about the events sees.

# Coverage and readings
%%%
tag := "calls-coverage-and-readings"
%%%

The table sums up the chapter.

:::table +header
*
  * construct
  * status
*
  * `call` and `invoke`, direct and indirect
  * modelled ({ref "calls-a-call"}[A call])
*
  * a call at another type
  * modelled for the two K&R shapes, otherwise `unsupported`
    ({ref "calls-calls-at-another-type"}[Calls at another type])
*
  * a call through null, poison, a label address or a pointer inside a block that is not code, or
    reaching a function of another convention
  * UB ({ref "calls-function-pointers-and-code-blocks"}[Function pointers and code blocks])
*
  * a direct call at another convention than its callee's, an indirect call in one other than C,
    the address of a function of another convention
  * refused (same section)
*
  * a call through a pointer outside its block, or a nonzero address without provenance that no
    block of the module holds or that two code blocks share
  * `unsupported` (same section)
*
  * `tail`, `musttail`
  * modelled; a store to a hidden block UB; a load from the caller's `alloca` UB when the call
    passes no `byval` argument, from another hidden block `unsupported`; a volatile access judged
    so in that `alloca`, `unsupported` in another hidden block; an access of no byte to a hidden
    block `unsupported` ({ref "calls-tail-calls"}[Tail calls])
*
  * a `musttail` call forwarding `...`
  * refused
*
  * a call to a declaration
  * an environment frame ({ref "calls-external-calls-are-environment-frames"}[External calls
    are environment frames]); unwinding, an aggregate or vector result, a pointer result outside
    address space 0, a `realloc` or `free` kind's result, another C standard library name
    `unsupported`
*
  * callbacks
  * modelled; outside the external's `memory(...)` or `willreturn` `unsupported`; breaking its
    `norecurse`, `nofree` or `nosync` cut ({ref "calls-callbacks"}[Callbacks])
*
  * a callee that may return twice
  * `unsupported` ({ref "calls-no-non-local-jumps-from-the-environment"}[No non-local jumps from
    the environment])
*
  * `llvm.va_start`, `llvm.va_copy`, `llvm.va_end`
  * modelled; other conventions refused, and `va_start`, `va_copy` in a module that declares
    `pthread_create` ({ref "calls-variable-arguments"}[Variable arguments])
*
  * `va_arg`
  * refused
*
  * `invoke`, `landingpad`, `resume`, `llvm.eh.typeid.for`, the Itanium personality
  * modelled ({ref "calls-exceptions"}[Exceptions])
*
  * `filter` clauses, Windows exception handling, `callbr`, other personalities
  * refused
*
  * `__cxa_rethrow`, catching an exception twice, ending one with a destructor, catches that need
    the class hierarchy or a pointer to member
  * `unsupported` ({ref "calls-the-c-exception-runtime"}[The C++ exception runtime])
*
  * an uncaught exception
  * `trap`, after the cleanups ({ref "calls-uncaught-exceptions-cleanups-then-trap"}[Uncaught
    exceptions: cleanups, then trap])
:::

Five rules are readings ({ref "readings"}[Readings of LangRef]):
{ref "readings-calls-through-a-null-pointer"}[Calls through a null pointer],
{ref "readings-norecurse-cycles-on-the-call-stack"}[norecurse cycles on the call stack],
{ref "readings-a-result-other-than-the-returned-argument"}[A result other than the returned
argument], {ref "readings-tail-callees-reading-the-callers-alloca"}[Tail callees
reading the caller's alloca] and {ref "readings-loads-from-a-frame-a-tail-call-hides"}[Loads from
a memory frame a tail call hides]. Four readings have their reasons here: the two K&R shapes, the
order of `writable` store-backs and `byval` copies
({ref "calls-a-calls-arguments-in-three-passes"}[A call's arguments in three passes]), the
numbering of selectors across the module, and unwinding in one phase. The chapter's three named
assumptions, `callbacks-within-attributes`, `cxx-main-not-called` and `no-nonlocal-jump`, are
gathered in {ref "limits-assumptions-about-the-environment"}[Assumptions about the environment].

```lean -show
end LLVM2LeanManual.Calls
```
