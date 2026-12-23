import VersoManual
import LLVM2Lean
import LLVM2Lean.Tests.IR.Refine.Freeze

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Refinement" =>
%%%
tag := "refinement"
%%%

An optimiser replaces a function by another one. The new function may show fewer behaviours than
the old one, never one that the old one could not show; where the old one has undefined behaviour,
anything goes. FVM states this as a relation between two programs, refinement
({ref "choice-layer-refinement" (remote := "fvm")}[FVM's manual, "Refinement"]), with parameters
that a language fixes. Proofs about one program are the subject of
{ref "program-logic"}[The program logic] instead.

:::table +header
*
  * part
  * what it gives
*
  * The relation for LLVM, What a refinement preserves, Time travel
  * the class of outcomes read as any behaviour, and what a refinement then says about LLVM
*
  * Block injections, The memory relation, The state relation
  * how the values, memories and states of two programs are compared
*
  * Calls refine
  * how a refinement of steps carries to blocks, functions and calls, and what the strict parts cost
*
  * Five optimisations
  * the optimisations proved on modules the front end reads
:::

```lean -show
namespace LLVM2LeanManual.ProofsRefinement
open LLVM2Lean LLVM2Lean.IR FVM FVM.SemM
```

# The relation for LLVM
%%%
tag := "refinement-the-relation-for-llvm"
%%%

A program of the semantics reads two _oracles_ at counters its state carries: the internal oracle
resolves the choices LangRef leaves to the implementation, the environment oracle answers for the
system outside the program ({ref "semantics-oracles"}[Oracles]). At fixed oracles and start state,
its _run_ halts with a result or an outcome after a list of _events_, such as output and returns
from external functions, or never ends, with a stream of events
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]).

FVM's relation `RefinedBy U Rv Rs src tgt` ({name}`FVM.SemM.RefinedBy`) says that the target `tgt`
may replace the source `src`. A language supplies the class `U` of outcomes that the source may
read as any behaviour, the relation `Rv` on results and `Rs` on states. The relation holds when:

- for every environment oracle, which both programs read
  ({ref "choice-layer-two-oracles-in-a-refinement" (remote := "fvm")}[two oracles]),
- for every two start states related by `Rs`,
- for every internal oracle of the target,
- some internal oracle of the source gives a run that reaches an outcome of the class, or that
  _matches_ the target's run: both halt after the same events, with the same outcome or with
  results related by `Rv`, in states related by `Rs`, or both run for ever with the same events
  ({ref "choice-layer-matching-runs" (remote := "fvm")}[Matching runs]).

The source thus picks its internal choices knowing the target's whole run.

LLVM2Lean's class is {name LLVM2Lean.IR.Outcome.IsUB}`Outcome.IsUB`: only `ub`, the outcome of a
step that commits undefined behaviour (UB). Every other outcome is matched, each for its reason.
LangRef ("'`llvm.trap`' Intrinsic") and C17 (7.22.4.4, "The exit function") give `trap` and `exit` a
meaning, so a target may not show one that no run of the source shows, unless a run of the source
reaches `ub`, nor lose one that the source reaches whatever its internal choices. The semantics
makes no claim about an `unsupported` or `illFormed` run, and a `cut` run, one that breaks an
assumption about the environment, is not one of the program's runs: read as any behaviour, either
would let a source that reaches it accept every target
({ref "choice-layer-the-strength-of-a-refinement" (remote := "fvm")}[The strength of a refinement]).
Exhaustion, `oom` and `stackOverflow`, is reported as such, though LangRef makes an `alloca` without
stack space undefined ("'`alloca`' Instruction"), and the relation follows the outcome's kind. One
proved optimisation widens the class ({ref "refinement-five-optimisations"}[Five optimisations]).

# What a refinement preserves
%%%
tag := "refinement-what-a-refinement-preserves"
%%%

A refinement here gives two things.

- *Behaviour inclusion.* With equality on results and, on states,
  {name FVM.SemM.IntEqv}`IntEqv`, equality but for the internal counter, every behaviour of the
  target is one of the source's: its result or outcome, its events and its final state
  ({name}`FVM.SemM.beh_of_refines`;
  {ref "choice-layer-outcomes-read-as-any-behaviour" (remote := "fvm")}[any behaviour]).
- *Safety transfer.* A triple proved on the source, whose outcome postcondition excludes `ub`,
  gives a triple of the target ({name}`FVM.SemM.triple_of_refines`;
  {ref "choice-layer-safety-along-a-refinement" (remote := "fvm")}[safety]), under side conditions
  that hold when, say, `Rs` is reflexive, the precondition does not read the internal oracle and the
  postconditions carry along `Rv` and `Rs`. It holds whatever runs the semantics sends to `ub`: a
  safe source reaches none.

What it says about LLVM depends on the semantics, which has UB only where LangRef, C17, C++ or
POSIX say so, where LangRef states a guarantee that LLVM's optimiser acts on, or where llubi's
reading settles a case no pass acts on; elsewhere it gives the standard's meaning or answers
`unsupported`
({ref "coverage-exact-or-unsupported"}[Exact, or `unsupported`]). The exceptions are the three named
deviations under which it has UB or poison where LangRef has a defined value
({ref "readings-deviations-that-add-undefined-behaviour"}[Deviations]):

- `undef`, and memory never written, read as poison
  ({ref "readings-undef-read-as-poison"}[`undef`];
  {ref "readings-uninitialised-memory-reads-as-poison"}[memory]);
- an access's alignment checked over every placement of its block
  ({ref "readings-alignment-checked-over-every-layout"}[alignment]);
- the poison that `initializes` leaves on a byte stored through a pointer the environment produced
  (the deviations' table).

Each of them can make a refinement hold here that fails under LangRef: a source run in which one
leads to UB, or puts poison in the result, admits targets that LangRef forbids. Under equality on results,
a poison one can also make a refinement fail that LangRef allows: `ret i32 -1` does not refine a
source that returns `or i32 undef, -1`, which here returns poison. In the program of `undef`'s
reading, `%x = or i32 undef, -1`, then a branch on `icmp eq i32 %x, -1`, LLVM always takes the first
branch and returns 1, while here the branch is UB. Every target therefore refines the source here,
one that returns 2 included.

None of the five optimisations of this chapter reaches a deviation: their modules hold no `undef`,
no load, store, `cmpxchg` or global, and none of those attributes. Whether each then holds under
LLVM's rules rests on the semantics agreeing with LLVM on those modules, which is tested against
llubi, LLVM's optimiser and native runs, not proved ({ref "fidelity"}[Fidelity]).

The relation is also stricter than LangRef where LangRef's UB is a property of the whole run. A
`mustprogress` function that loops for ever without progress has UB (LangRef `c46feed`, "Function
Attributes"), which the semantics states of the run, for the progress claims
({ref "progress"}[Termination and progress]), not as an outcome. So a target that deletes such a
loop, as LangRef allows, does not refine its source, whose run never ends.

# Time travel
%%%
tag := "refinement-time-travel"
%%%

`UndefinedBehavior.md` lets UB erase the observable behaviour that comes before it only across
calls marked `willreturn`: "Without `willreturn`, UB in LLVM will never exhibit time-traveling
around observable behavior" (`UndefinedBehavior.md` at `c46feed`, "Time Travel").

FVM's relation reads time travel through its quantifiers
({ref "machine-layer-time-travel" (remote := "fvm")}[time travel]). Fix an environment oracle.
If some resolution of the source's internal choices reaches the UB, the source picks it and admits
every target run, even one without the events shown before the UB. Only when no resolution reaches
the UB, because the environment's answers end the run first, keep it running for ever or lead it
elsewhere, must the target match a source run, events included
({ref "choice-layer-the-strength-of-a-refinement" (remote := "fvm")}[limits of a refinement]). So
a refinement keeps the output and the other events that a source shows before UB only under the
environment answers with which the source never reaches that UB.

An external call that the semantics runs as an environment frame, not as a built-in library
function ({ref "calls-external-calls-are-environment-frames"}[environment frames]), reads such
answers, its _actions_ ({ref "calls-environment-actions-and-callbacks"}[actions]). The
environment may exit, abort or spin for ever, which `willreturn` removes; unwind, which the
semantics answers `unsupported` and `nounwind` removes; or call back into the module, which
`nocallback` removes, as does a module that exports no function. Take this source:

```
declare void @ext()

define void @f() {
  call void @ext()
  unreachable
}
```

Under the answer `abort`, the run of `@f` traps at the call, before the `unreachable`, so a target
must trap there too: it keeps the call, as `UndefinedBehavior.md` requires. Declare `@ext`
`willreturn nounwind nocallback` instead, and no action ends the run at the call. The call then
returns under every answer, so the source reaches the UB on every run, and the target `unreachable`
alone refines it, as `UndefinedBehavior.md` allows. A declaration whose result or memory effect the
semantics does not model answers `unsupported` at the call instead, and a target must match that.

The output functions that the semantics runs itself, `puts`, `putchar` and `printf`, read one such
answer too, after their checks and reads and before their effects. Unless the call is
`willreturn`, it may end the process by a trap, as a signal such as POSIX's `SIGPIPE` does, or
block the call for ever, as a write to a full pipe does
({name LLVM2Lean.IR.Libc.outAct}`Libc.outAct`;
{ref "library-output-as-trace-events"}[Output as trace events]). A source that prints a string
with `puts` and then reaches `unreachable` thus traps or waits before the UB under some answers,
and a target that drops the call does not refine it, as `UndefinedBehavior.md` requires. The zero
answer lets the call go on, as llubi's runs do.

Safety claims are unaffected: the reading of UB as an outcome and the any-behaviour reading agree on
every specification but the one that allows everything
({ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome];
{ref "effects-layer-time-travel-at-every-oracle" (remote := "fvm")}[FVM]).

# Block injections
%%%
tag := "refinement-block-injections"
%%%

A _block injection_ ({name LLVM2Lean.IR.Inj}`Inj`) maps each source block to a target block, or to
none. A target may lack a block the source allocated, or number its blocks differently, so block
identifiers cannot be compared directly. Through an injection `j`
({name LLVM2Lean.IR.Val.InjRefines}`Val.InjRefines`), a source pointer is refined by the pointer
into its image block, at the same offset, with the same roots
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]); an address
without provenance by the same address; poison by any pointer. A pointer into a block that `j` maps
to none is refined by no pointer, while poison in its place is refined by any.

A byte of memory, which carries poison per bit ({ref "memory-bytes"}[Bytes]), is refined bit by
bit: a poison bit by any bit, so a fully poison byte by any byte, a pointer fragment included. A
pointer fragment is refined only by the same fragment of the injected pointer, and an unspecified
byte only by itself. Integer values,
which carry poison per value, are refined as a whole: poison or equal.

The injection has no offset shift, which would let a source block become part of a larger target
block: LLVM's allocated objects are separate, and no optimisation here merges them.

At the identity injection, the relation is the order `⊑` on values, poison below every value
({ref "types-and-values-refinement-of-values"}[Refinement of values];
{name LLVM2Lean.IR.Val.injRefines_id_iff}`Val.injRefines_id_iff`). So the facts proved there, each
operation monotone and its UB check antitone, are the identity case here.

# The memory relation
%%%
tag := "refinement-the-memory-relation"
%%%

{name LLVM2Lean.IR.MemRel}`MemRel` `j ms mt` relates a source memory `ms` to a target memory `mt`
through `j`:

- the null block is mapped to itself, and `j` is injective;
- mapped blocks have the same metadata (size, alignment, base address, kind of object, whether it is
  alive, address space and the rest) and bytes refined bit by bit;
- every target block is the image of a source block, and every alive source block is mapped;
- the blocks each memory frame holds ({ref "memory-frame-ownership-in-one-record"}[Memory frames])
  correspond through `j`, and the stack charge, the bytes a stack budget counts, and its
  high-water mark are equal.

The base address is equal because a block's address is an internal choice made at allocation
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses]), so the source can always
draw the address the target drew ({name LLVM2Lean.IR.MemRel.alloc}`MemRel.alloc`). Then
`ptrtoint` and pointer comparison give the same results on both sides.

Alive blocks coincide so that the two sides occupy the same address ranges, which lets the source
follow the target's next allocation. A block that the target elides may therefore not stay alive
in the source.

The memory laws cover the access check, scalar loads and stores, `memset`, `memcpy`, `free`, memory
frame pushes and pops, and allocation; `memmove`, `calloc`, `realloc`, aggregate accesses and atomic
updates have none. The access check gives the same answer on both sides; the other laws use
{name LLVM2Lean.IR.ExRefines}`ExRefines`: a source operation that is UB admits any target result;
otherwise both sides end with the same outcome, or both succeed with related results. Allocation is
in the _predicted_ form: `j` already maps the source's next block to the target's next block, the
form that a fixed injection needs ({ref "refinement-the-state-relation"}[The state relation]).

*Example.* A source memory with a poison byte is refined by a target memory with a 7 in its place,
at the identity injection. In the code, `.val ⟨1, 0, []⟩` is a pointer into block 1 at offset 0
with no roots, and the last argument of a load is its alignment:

```lean
/-- One alive block of 4 bytes at address 16, after the null block. -/
def m0 : Mem :=
  { Mem.empty with
    blocks := #[BlockMeta.null,
      { size := 4, align := 4, addr := 16, kind := .global, live := .alive }] }

def ms : Mem := m0.writeBytes 1 0 [Byte.poison]
def mt : Mem := m0.writeBytes 1 0 [Byte.ofBits 7]

theorem rel : MemRel Inj.id ms mt :=
  (MemRel.refl_id m0).writeBytes rfl 0 (.cons (Byte.InjRefines.poison_left _) .nil)

example : ExRefines (Val.InjRefines Inj.id)
    (ms.load (.int 8) (.val ⟨1, 0, []⟩) 1) (mt.load (.int 8) (.val ⟨1, 0, []⟩) 1) :=
  rel.load rfl (.val rfl rfl rfl) 1

#guard (ms.load (.int 8) (.val ⟨1, 0, []⟩) 1).toOption == some (.int 8 .poison)
#guard (mt.load (.int 8) (.val ⟨1, 0, []⟩) 1).toOption == some (.int 8 (.val 7))
```

The relation is the identity relation of `m0` after one write of related bytes, and the load law
relates the two loads: poison and 7.

# The state relation
%%%
tag := "refinement-the-state-relation"
%%%

{name LLVM2Lean.IR.StRel}`StRel` `j ss st` relates two states: their memories by `MemRel j`; the
same environment counter; the addresses of the module's globals, functions, declarations and labels,
and the caught exceptions, through `j`; and, equal, the active functions, the activations' records
(the limits each activation runs under, {ref "attributes-terms-used-throughout"}[Terms used
throughout]) and the other fields that later steps read. The internal counter is free, and so is a
pending refusal of a threaded step.

The same environment counter shares the environment answers, which are read at it. A free internal
counter lets each side read its own internal oracle at its own positions; the congruences of the
next section realign them. Equality keeps the two sides on one path where later steps read these
fields: they mint the same roots, take the same fast path for effect checks, judge the activations'
limits and the environment's accesses alike, and run the same exit handlers.

FVM's relation takes one state relation for the whole run, so `j` is fixed: it must predict every
block that both runs will allocate. A transformation that allocates differently would need, through
the injection, one that grows along the run, which the relation does not have.

The activations' records are compared by equality, since no law relates the checks that read them
through an injection; equality agrees with mapping them through `j` only at the identity, or while
they name no block. States equal but for the internal counter are related at the identity
({name LLVM2Lean.IR.StRel.of_intEqv}`StRel.of_intEqv`), so behaviour inclusion is that case.

# Calls refine
%%%
tag := "refinement-calls-refine"
%%%

FVM's congruences lift refinement from steps to programs, through bind, loops and calls
({ref "choice-layer-congruence" (remote := "fvm")}[Congruence]). Their side condition is that the
source be _relocatable_: its run depends on the internal oracle only through the answers it reads,
so it runs alike when those answers sit at other positions
({ref "choice-layer-the-side-condition-on-the-source" (remote := "fvm")}[The side condition on
the source]). LLVM2Lean proves it for its state primitives: each ignores the internal counter. It
also proves it for the whole frame semantics, one definition at a time: the set-up of a call
({name LLVM2Lean.IR.reloc_init}`reloc_init`), every step, of a defined function or of the
environment ({name LLVM2Lean.IR.reloc_fstep}`reloc_fstep`), and the return to a frame
({name LLVM2Lean.IR.reloc_resume}`reloc_resume`). So every call of every module is relocatable
({name LLVM2Lean.IR.Module.reloc_call'}`Module.reloc_call'`), and the side condition of
{name LLVM2Lean.IR.Module.call_refines}`Module.call_refines` holds of any source module.

Two laws on choices do most of an optimisation's work. The source may answer an internal choice as
it likes ({name LLVM2Lean.IR.refines_choose_left}`refines_choose_left`), or drop one whose answer
it never uses ({name LLVM2Lean.IR.refines_drop_choose}`refines_drop_choose`): an optimisation
that folds an internal choice, such as `freeze`'s, is the source fixing its answer.

## Refinement between LLVM programs
%%%
tag := "refinement-refinement-between-llvm-programs"
%%%

FVM runs a call on a machine with a stack of frames
({ref "machine-layer-frame-semantics" (remote := "fvm")}[Frame semantics]): a frame is set up when
called, steps until it calls or returns, and resumes when its callee returns. Two theorems lift
refinement to a call of a module, {name LLVM2Lean.IR.Module.call}`Module.call`, for any class and
relations.

- *Per frame* ({name LLVM2Lean.IR.Module.call_refines}`Module.call_refines`): if the target's
  set-up, steps and resumption each refine the source's, for related inputs, related calls refine,
  and the machine handles calls and recursion. Steps go in lockstep, one instruction each, so this
  form cannot remove an instruction.
- *Per block* ({name LLVM2Lean.IR.Module.call_fn_refines}`Module.call_fn_refines`): if the two
  entries are related, and each block body of the target refines the source's from related labels
  and local values, a call of the function refines. The blocks go in step, so a block may run a
  different number of instructions on each side. The bodies' own calls are each module's calls,
  about which the theorem assumes nothing: a body that calls the function being replaced would need
  the conclusion as a premise.

*What the strict parts cost.* Exhaustion is matched, and the memory relation keeps the stack charge
and its high-water mark equal, so that a stack budget judges both sides alike. A target
that uses less stack, as LLVM's passes mem2reg and SROA do when they promote an `alloca` to
registers (every `alloca` is charged under the default cost model), reaches a lower high-water mark
from a start state whose mark the call raises, and allocates a block fewer, which a fixed injection
cannot predict: neither of the library's state relations relates its final state to the source's. An
external call's event shows its pointer arguments with their block identifiers, so under an
injection that renumbers blocks a pointer passed to the environment gives other events. Every
optimisation proved here is stated at the identity case.

# Five optimisations
%%%
tag := "refinement-five-optimisations"
%%%

Five optimisations are proved on modules that the front end reads, as behaviour inclusion (malloc
elision up to `errno`, below), for every defined argument and every configuration, the semantics'
settings such as the stack budget and how floating-point results are read; malloc elision fixes one
setting:

:::table +header
*
  * optimisation
  * how the source matches the target
*
  * `freeze` of a `noundef` argument and of a constant, folded
  * it drops two internal choices whose answers it never uses
    ({ref "types-and-values-freeze"}[Freeze]: `freeze` draws one per scalar leaf, poison or
    not)
*
  * a `malloc` whose result only reaches `free`, removed
  * it answers "fail" to `malloc`'s success choice, and `free` of null does nothing
    ({ref "library-allocations-that-may-fail"}[Allocations that may fail])
*
  * a `linkonce_odr` function's body replaced by an equivalent one, at a caller
  * the two bodies give the same result through a real call; separately, a call that picks one
    of the definitions the linker may keep is refined by either, a choice that runs of a module
    never make ({ref "choice-layer-decoders" (remote := "fvm")}[decoders];
    {ref "modules-odr-definitions"}[`odr` definitions])
*
  * `llvm.fmuladd` lowered to `llvm.fma`, or to `fmul` then `fadd`
  * it answers its "fused or not" choice, then the index of the target's result among its own
    candidates ({ref "floating-point-contractions"}[Contractions])
*
  * an `fmul contract` and `fadd contract` pair fused, or rounded twice
  * it answers the contraction's choice the same way
:::

Malloc elision needs no injection, and could not use one in general: while its elided block is
alive, the target may allocate over its addresses
({ref "refinement-the-memory-relation"}[The memory relation]). It holds without the interpreter's
heap cap, as the safety claims do, and with a wider class. A function may declare that it writes but
never reads memory beyond the program's reach, such as the allocator's state
(`memory(inaccessiblemem: write)`); while its activation is live, `malloc` and `free`, which read
that state, answer `unsupported`, and the theorem reads that answer as any behaviour too: it says
nothing about such calls.

Malloc elision holds up to the running thread's `errno` object. The failing `malloc` its source
takes stores `ENOMEM` there
({ref "library-attributes-on-built-in-library-functions"}[Attributes on built-in library functions]),
and the target stores nothing. Its relation, {name LLVM2Lean.IR.ErrEqv}`ErrEqv`, is behaviour
inclusion's once the object's bytes are forgotten, and the steps the two sides share read none of
them ({name LLVM2Lean.IR.ErrBlind}`ErrBlind`). In a thread of a GPU launch, which has no `errno`
object, it is behaviour inclusion itself. The class widens once more: a store into an `errno` object
that is not a block of an `int`'s size is ill-formed, in a state that no linked program reaches, and
the theorem reads that answer as any behaviour too.

In the two floating-point rows, the two sides read the internal oracle a different number of
times, which FVM's congruence through bind allows
({ref "choice-layer-refinement-through-bind" (remote := "fvm")}[through bind]).

*Example.* The `freeze` folding, on the function the test module `LLVM2Lean.Tests.IR.Refine.Freeze`
reads (data layout and triple omitted). The source:

```
define i32 @f(i32 noundef %x) {
  %y = freeze i32 %x
  %c = freeze i32 7
  %r = add i32 %y, %c
  ret i32 %r
}
```

The target:

```
define i32 @f(i32 noundef %x) {
  %r = add i32 %x, 7
  ret i32 %r
}
```

The theorem {name LLVM2Lean.Tests.IR.Refine.Freeze.freeze_fold}`freeze_fold` states that, at every
configuration and for every defined argument, the target's call refines the source's:

```lean -show
open LLVM2Lean.Tests.IR.Refine.Freeze
local instance : Who := Who.main
```

```lean
example (cfg : SemCfg) (x : BitVec 32) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Module.call cfg freezeSrc ⟨.fn 0, [.int 32 (.val x)], [], {}⟩)
      (Module.call cfg freezeTgt ⟨.fn 0, [.int 32 (.val x)], [], {}⟩) :=
  freeze_fold cfg x
```

The call `⟨.fn 0, [.int 32 (.val x)], [], {}⟩` runs function 0, `@f`, on the defined value `x`,
with no argument types or attributes from a call site. A poison argument is UB at entry on both
sides, under `noundef`, so that case holds trivially; the statement leaves it out.

# Coverage and readings
%%%
tag := "refinement-coverage-and-readings"
%%%

The chapter models no construct of LangRef: it states what the semantics lets one prove about two
programs. Its subjects, and what holds of each:

:::table +header
*
  * subject
  * what holds
*
  * refinement of steps, blocks, functions and calls
  * proved; behaviour inclusion and safety transfer under this semantics
    ({ref "refinement-what-a-refinement-preserves"}[What a refinement preserves])
*
  * injections other than the identity
  * the memory laws hold for any fixed injection; no proved optimisation uses one; no injection
    grows along a run
*
  * time travel (`UndefinedBehavior.md`)
  * the any-behaviour reading of FVM's relation; an external or built-in output call that is not
    `willreturn` may end or block the run, so a target keeps it before UB
    ({ref "refinement-time-travel"}[Time travel])
*
  * the choice among `odr` definitions
  * a decoder of FVM's that the semantics does not use; a run of a module runs its one definition
    ({ref "modules-odr-definitions"}[`odr` definitions])
*
  * optimisations proved
  * five ({ref "refinement-five-optimisations"}[Five optimisations])
:::

The named deviations that add UB or poison let the relation accept targets that LangRef forbids,
and matching every outcome but `ub`, and every divergence, makes it stricter than LangRef
({ref "refinement-what-a-refinement-preserves"}[What a refinement preserves]).

```lean -show
end LLVM2LeanManual.ProofsRefinement
```
