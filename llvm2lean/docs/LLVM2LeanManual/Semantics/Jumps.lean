import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Non-local jumps" =>
%%%
tag := "jumps"
%%%

C's `setjmp` and `longjmp` (C17 7.13) run in LLVM2Lean: a `setjmp` records its activation, a
`longjmp` through the same buffer ends the frames above that activation and makes the `setjmp`
call return a second time. LLVM IR has no instruction for either. A `setjmp` is a call of a
declaration marked `returns_twice`, which "can return twice" and "disables some optimizations
(like tail calls) in the caller" (LangRef `c46feed:2705-2709`); a `longjmp` is an ordinary call.
LangRef says nothing of what memory holds at the second return. LLVM's code decides it, and the
semantics follows that code at every optimisation level
({ref "readings"}[Readings of LangRef]).

The LLVM machine is unchanged. A generic wrapper of FVM's frame semantics,
{name FrameWrap.withJump}`FrameWrap.withJump`, puts a list of records beside each frame
and runs the jumps; LLVM supplies which calls are jumps, where they take effect and what the
landing does to memory ({name LLVM2Lean.IR.Sjlj.semJL}`semJL`). A module that declares no jump
primitive runs exactly as without the wrapper
({name LLVM2Lean.IR.Sjlj.callJ_eq}`callJ_eq`).

The published safety claims for a module that jumps are
{name LLVM2Lean.IR.Sjlj.SafeCallJL}`SafeCallJL` and
{name LLVM2Lean.IR.Sjlj.SafeCallWithinJL}`SafeCallWithinJL`, stated at LLVM's bodies
({name LLVM2Lean.IR.Sjlj.bodies}`bodies m`, the bodies of the record hooks). Each equals the plain
claim on a module that declares no primitive
({name LLVM2Lean.IR.Sjlj.safeCallJL_iff}`safeCallJL_iff`).
{name LLVM2Lean.IR.Sjlj.SafeCallJ}`SafeCallJ` and
{name LLVM2Lean.IR.Sjlj.SafeCallWithinJ}`SafeCallWithinJ` are the forms for any bodies.

# The primitives and where they take effect
%%%
tag := "jumps-the-primitives"
%%%

A primitive is a declaration known by its name
({name LLVM2Lean.IR.Sjlj.primOf}`primOf`): the C library's `setjmp`, `_setjmp`, `sigsetjmp` and
`__sigsetjmp`, and `longjmp`, `_longjmp`, `siglongjmp` and `__longjmp_chk`, which glibc's headers
call; and TinyGo's pair ({ref "types-and-values-inline-assembler-expressions"}[Inline assembly]).
A module that declares one runs on the jump machine.

A `setjmp` takes effect only where LLVM itself sees a second return
({name LLVM2Lean.IR.Sjlj.siteOK}`siteOK`): a direct `call`, not `tail`, of a declaration marked
`returns_twice`. Elsewhere LLVM compiles the call as returning once, so the call is `unsupported`:
an `invoke`, a `tail` call, a call through a pointer, a declaration without the attribute, a call
by the environment. A jump takes effect at any `call`. The semantics runs the module without the
attribute on those calls ({name LLVM2Lean.IR.Module.forJumps}`Module.forJumps`), since the plain
semantics refuses every call that may return twice.

A `setjmp`'s first return is zero (C17 7.13.1.1p3). Its second return is the jump's value, and 1
for a value of 0 (C17 7.13.2.1p4).

# The buffer and the record
%%%
tag := "jumps-the-buffer-and-the-record"
%%%

The buffer is ordinary memory. A `setjmp` writes bytes the environment chooses, integers without
provenance, over the first 96 bytes of the buffer, where glibc keeps its registers, its mask flag
and its shadow-stack pointer ({name LLVM2Lean.IR.Sjlj.markBody}`markBody`). It records them with
its activation, under the buffer's location: its block and offset, without the pointer's roots, so
a copy of the pointer names the same buffer.

A jump reads the buffer and lands at the innermost live activation that holds a record there. The
jump is UB when no live activation holds one (C17 7.13.2.1p2): the recording activation has
returned, no `setjmp` ran on the buffer, or the buffer is a copy of another. It is UB too when the
buffer changed since the record, even if it holds the same bytes again: the record watches the
buffer at every step of its activation. A buffer that is not a
pointer with provenance, an address made by `inttoptr`, is `unsupported`.

# Frames the jump passes
%%%
tag := "jumps-frames-the-jump-passes"
%%%

LLVM treats a `longjmp` out of a call as an unwind. A frame the jump passes ends as an unwind ends
it, with no landing pad run ({name LLVM2Lean.IR.Sjlj.endPending}`endPending`): its pending call's
copies and its memory frame end. Two passes are UB, since LLVM's code relies on the call
returning or unwinding normally:

- leaving a call that is both `nounwind` and `willreturn`, which LLVM counts as reaching its
  successor;
- leaving an `invoke` whose landing pad has a cleanup or a catch clause. This over-reports C++'s
  rule (C++ `[csetjmp.syn]` p2: UB when a `catch` and `throw` in place of the pair would run a
  non-trivial destructor), since a catch clause runs no destructor.

An environment frame stops the jump. The start frame, or a frame that runs the exit handlers, makes
it UB: no activation holds the record, or the jump would end an exit handler's call (C17
7.22.4.4p3). Any other environment frame is a callback's caller, library code the walk cannot see
past: `unsupported`.

# Memory at the landing
%%%
tag := "jumps-memory-at-the-landing"
%%%

C17 makes indeterminate, after the jump, the non-volatile automatic objects of the function that
called `setjmp` and that "have been changed between the setjmp invocation and longjmp call"
(7.13.2.1p3). LLVM's passes make more values unreliable than C does, and sometimes fewer. The
landing applies LLVM's rule outside `optnone`, and C's under it
({name LLVM2Lean.IR.Sjlj.landMemory}`landMemory`).

- *LLVM's rule.* An object is hidden from the jump when LLVM's alias analysis (BasicAA) may answer
  that the jumping call cannot access it: an `alloca` not captured before the `setjmp` call, or any
  local object (an `alloca`, a `byval`, `noalias` or `sret` parameter's memory, a `noalias` call's
  result such as `malloc`'s) not captured before the jumping call and not passed to it. Every byte
  of a hidden object written between the record and the landing becomes poison, even when it holds
  its value from the record again. DSE may delete a store before the jumping call, LICM may sink it
  and GVN may forward a value from before the `setjmp`, so a later read may see either value.
  "Captured" counts only the uses LLVM's own passes cannot remove
  ({name LLVM2Lean.IR.Sjlj.capturedBefore}`capturedBefore`). A store of the object's address into
  another `alloca` counts when that `alloca` is itself captured, before the call or by it: SROA
  keeps the stores into an `alloca` whose address escapes, and may remove the others. A TinyGo
  defer record stored into its defer frame, which the running task holds, is so captured.
- *Two additions.* Every byte of an `alloca` that a call writes in place of a copy (MemCpyOpt's
  call slot) becomes poison, written or not. A value the function recomputes after the landing from
  a level redefined since the record becomes poison: the code generator may recompute it from the
  new value.
- *C's rule, under `optnone`.* No pass runs, so a read sees the last store. The landing makes
  poison every written byte of the function's `alloca`s and `byval` and `sret` parameters, which C17
  makes indeterminate.
- *Exemptions.* An `alloca` whose every access is volatile and that is captured nowhere keeps its
  contents. A block dead at the landing is skipped. The buffer's own bytes are never poisoned, so a
  second jump through the same buffer stays defined.

Outside `optnone` the semantics checks LLVM's narrower rule only, so a proof about such a module
rests on the assumption `setjmp-locals` (below).

The stack is restored at the landing when an `alloca` may run after the record: the record takes a
save point through `llvm.stacksave`. A jump that would leave the scope of a variable-length array
entered since the record is `unsupported`, and so is `va_start` in a variadic function that took
such a save point before it.

# Limits and costs
%%%
tag := "jumps-limits-and-costs"
%%%

The landing rule may keep a value LLVM could change in two cases:

- an object reached at the record only through memory, such as an allocation in a branch that does
  not dominate the record, is not hidden from the jump;
- a store of the pointer that dead-store elimination deletes can also make the rule miss.

In these places the rule poisons more than LLVM changes, which is safe but costs valid programs:

- every pointer a defined function returns counts as an object;
- the arguments of C-library declarations, and captures that do not come before the call, do not
  count as captures;
- a C `jmp_buf` inside a larger object is poisoned outside its 96 bytes;
- a variadic function with a `llvm.stackrestore` after the record is `unsupported` at `va_start`,
  as with an `alloca` after the record.

Two cases are refused as `unsupported`: a jump primitive called at a type other than its
declaration's, and a jump that leaves a variably modified scope entered since the record.

One item is open. For a jump in flight, the alias-metadata check
({name}`LLVM2Lean.IR.AAWrites.of`) does not see the landing's poison writes
({ref "metadata-the-alias-judgement"}[The alias judgement]).

# Threads
%%%
tag := "jumps-threads"
%%%

A module that starts a thread runs on the pool over the plain semantics, where the primitives are
`unsupported`. A launched thread has no start frame to stop a jump that escapes it.

# Running and reporting a module that jumps
%%%
tag := "jumps-running-and-reporting"
%%%

`llvm2lean-run` runs a module that declares a primitive on the jump machine
({name LLVM2Lean.IR.Sjlj.runPJ}`runPJ`, and its exact run `runExactPJ`). A finished run is the
reference run of the jump semantics at the same oracles
({name LLVM2Lean.IR.Sjlj.ExecJ.run_done}`ExecJ.run_done`), and the alias metadata's judgement holds
of it exactly when the run counts no violation
({name LLVM2Lean.IR.Sjlj.AATap.loopPJ_done}`AATap.loopPJ_done`). A jump that leaves `main`'s caller
is UB. A run cut by its fuel is a `timeout`: the search for a silent cycle runs on the plain
machine only.

`--assumptions` lists each primitive with the kind `jump`, and, for each call of C's `setjmp`, the
assumptions the IR cannot check:

:::table +header
*
  * label
  * what it asks of the program
  * when it is listed
*
  * `setjmp-context`
  * `setjmp` stands in one of the contexts C17 7.13.1.1p4 allows (the whole controlling
    expression of a selection or iteration statement, compared with an integer constant there, or
    negated there, or a whole expression statement); any other context is UB (p5)
  * every `setjmp` call
*
  * `setjmp-vm-scope`
  * no jump returns into the scope of an identifier of variably modified type left since the
    `setjmp` (C17 7.13.2.1p2); a scope that allocates nothing leaves no trace in the IR
  * every `setjmp` call
*
  * `setjmp-locals`
  * a non-volatile local changed between the `setjmp` and the jump is not read after it (C17
    7.13.2.1p3); discharged by compiling the caller at -O0 (`optnone`)
  * a `setjmp` call in a function without `optnone`
*
  * `cxx-longjmp-destructors`
  * a jump skips no non-trivial destructor (C++ `[csetjmp.syn]` p2)
  * a `longjmp` call in a module that declares a C++ runtime function
:::

# The native twins
%%%
tag := "jumps-the-native-twins"
%%%

The rules above are checked against native runs. `corpus/sjlj` holds 44 C programs, each compiled
by Clang at -O0, -O1 and -O2 and run natively on x86-64 Linux, with the outcome C17 allows
(`manifest.tsv`); `corpus/tinygo` holds TinyGo's four. The interpreter runs every row
(`scripts/sjlj/manifest.py twins`), and `corpus/sjlj/interp.tsv` records each verdict, judged
against C17 (`vs_c17`) and against the native run (`vs_native`). The stage fails when a verdict
changes. The table reads as follows:

- `allowed` or `ub`: the verdict is one C17 allows. Most rows are so, among them every row where
  C17 makes the program UB through a buffer or an activation.
- `differs` with a value: the native run's result is not the one C17 gives, and the semantics
  follows what LLVM 23.1.6's code does. Five shapes are so, of three kinds: heap writes that DSE or
  LICM removes at a jumping call (P1, P5, N1), a store restored to the record's value (P10), and a
  C++ global made local by GlobalOpt (G1). The interpreter prints what the native run prints there,
  and each kind is a row of the readings ledger (`corpus/llvm-readings/README.md`). Two more kinds,
  a call-slot destination (P6, P6s) and a value sunk past the landing (P7b), also differ natively
  from C17; the semantics reads their bytes as poison, so their rows are `differs` with `ub`.
- `differs` with `ub`: the landing makes poison a value the optimised code keeps, and a later read
  is UB where the native run prints a value, C17's or the one LLVM's code gives. These rows
  over-report.
- `missed`: C17 makes the program UB and the run returns, because the IR keeps no trace of the UB
  (a `setjmp` called through a pointer that the optimiser made direct) or the landing does not see
  it.
- `refused`: `unsupported`, as in a module that starts a thread.
