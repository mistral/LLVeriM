import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Memory access and addressing operations" =>
%%%
tag := "memory-access"
%%%

Most of the undefined behaviour of an LLVM program lives in its memory instructions. In this
chapter an _access_ is a read or a write of a typed location through a pointer: a `load`, a
`store`, or an atomic instruction that does both. LangRef makes an access undefined when its
pointer is poison or null, points outside its object or into freed memory, writes to a constant or
to a stack object outside its lifetime, or claims an alignment the pointer does not have. For an
access of no byte, all but the poison, null and alignment rules read two ways, and llubi's reading
settles most of them ({ref "readings-accesses-of-no-byte"}[Accesses of no byte]).
`getelementptr`, by contrast, computes an address without touching memory, so a broken promise
there gives poison rather than undefined behaviour.

LLVM2Lean's idea is that each access is one operation of the memory, which answers it in a
single step, and that every access, plain, volatile or atomic, passes the same check before it
reads or writes a byte. A pointer names a block, the memory's unit of allocation, and an offset in
it, so the check judges the object the pointer was made from, not whatever lies at its address.
Each section says what one instruction adds to that check, in LangRef's order (LangRef `c46feed`,
"Memory Access and Addressing Operations").

A step, the run of one instruction, may give poison or end the run in an outcome such as `ub` or
`unsupported` ({ref "semantics-runs-and-outcomes"}[Runs and outcomes]). A result LangRef leaves
open, such as a block's address, is an internal choice ({ref "semantics-oracles"}[Oracles]), and
where LangRef's text admits several meanings, LLVM2Lean picks one, a _reading_
({ref "readings"}[Readings of LangRef]).

The memory itself, its blocks, bytes, lifetimes and stack budget, is the subject of
{ref "memory"}[Memory]; what a pointer is and what it is based on, of {ref "pointers"}[Pointers];
the orderings and the races between threads, of
{ref "memory-model"}[The memory model and atomic orderings].

```lean -show
namespace LLVM2LeanManual.MemoryAccess
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM

/-- How a run of `main` in the module `src` ends at the oracles `o`: its integer result, `ub`,
`unsupported`, or `refused` when the front end or the checker refuses the module. -/
def runOutcome (src : String) (o : Orc := Orc.zero) : String :=
  match elaborateText src with
  | .error _ => "refused"
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      match runAt {} m f [] o with
      | .ret _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
      | .ret _ (.error (.ub _), _) => "ub"
      | .ret _ (.error (.unsupported _), _) => "unsupported"
      | .ret _ _ => "other"
      | .div _ => "diverges"
    | _, _ => "refused"

/-- The oracles whose internal choices all answer `a`. -/
def answering (a : Nat) : Orc := { Orc.zero with int := fun _ => a }
```

# `alloca`
%%%
tag := "memory-access-alloca"
%%%

An `alloca` makes a fresh block in the memory frame of the activation that runs it
({ref "memory-frame-ownership-in-one-record"}[Memory frames]). Its bytes are poison, LLVM2Lean's
reading of the "undefined value" LangRef gives uninitialised memory
({ref "readings-uninitialised-memory-reads-as-poison"}[Uninitialised memory reads as poison]).
The block is alive from the start, unless the `alloca`'s result is an operand of a call to
`llvm.lifetime.start`, which makes the object "initially dead" (LangRef `c46feed`, "'alloca'
Instruction"). The block dies when the activation ends, on `ret` or on unwinding
({ref "calls-how-a-frame-ends-return-or-unwind"}[How a frame ends: return or unwind]).

The step that runs an `alloca`, {name LLVM2Lean.IR.allocaStep}`allocaStep`, acts in a fixed
order:

1. A poison element count is undefined behaviour, as LangRef says.
2. A size of `2^63` bytes or more is undefined behaviour, since no object may be larger than the
   largest signed index (LangRef `c46feed`, "Allocated Objects").
3. The step reads the internal choice that gives the block its address
   ({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]),
   and charges the block to the stack budget.
4. The step places the block at the address the choice decodes to. An answer that cannot be the
   block's address, such as one misaligned for it or, for a block that starts alive, inside a
   live block, is decoded to one that can; when no address is free, the run ends in `oom`.

The two checks of undefined behaviour come before the choice, so the step ends there before it reads
one: its undefined behaviour does not depend on the address the block would get, and the
interpreter's run at its default answers finds it whenever it reaches the `alloca`. The charge comes
before the placement, so an `alloca` over the budget ends in `stackOverflow` whatever address it
would have had. A placement that fails ends the run with the charge made, so the run's peak stack
use, the quantity a proof of a stack bound measures, counts the block.

The stack budget answers a gap in LangRef, which makes the instruction undefined "if there is
insufficient stack space for the allocation" but names no size. Read as undefined behaviour, that
sentence would let no proof show a program safe, since any `alloca` might exceed a limit nobody
states. LLVM2Lean charges each `alloca` to a budget, and a run that exceeds it ends in
`stackOverflow`, of kind `exhausted`: the run ran out of a resource, which says nothing about
whether the program is defined ({ref "memory-the-stack-budget"}[The stack budget]).

The charge follows the back end. An `alloca` in the entry basic block with a literal count
({name LLVM2Lean.IR.allocaStatic}`allocaStatic`) lies in the back end's fixed-size frame for the
function, which a cost model with the back end's frame sizes already charges; any other, such as a
variable-length array, is charged its size when it runs, rounded as the back end rounds it.
Without the back end's frame sizes, every `alloca` is charged its size.

An `alloca` without `align` takes its type's preferred alignment, as LLVM's parser does; LangRef
lets the target choose "any convenient boundary compatible with the type".

# `load` and `store`
%%%
tag := "memory-access-load-and-store"
%%%

Two situations the access check judges need a word first. A `tail` or `musttail` call promises that
the callee does not access "any value derived from the caller's stack frame" (LangRef `c46feed`,
"'call' Instruction"), so while the callee runs, the caller's stack blocks are _hidden_. A stack
block outside its lifetime, a _dead_ block, is kept but gives up its addresses, which a later block
may take; a pointer still names the dead block, so a read through it must say which of the two
objects it reads.

The check runs in this order, each case with its outcome:

1. A poison pointer is undefined behaviour (LangRef `c46feed`, "Poison Values").
2. A pointer made from an integer has an address but no block. Address 0, an address misaligned
   for the access, and a range that wraps past the top of the address space are undefined
   behaviour. Otherwise the access is checked against the block that holds the address, if its
   address was exposed before the cast and it holds the cast's address too, its alignment already
   judged on the address; it is undefined behaviour when blocks contain the address but none that
   holds it was exposed by then, and `unsupported` when the model cannot tell
   ({ref "pointers-accesses-through-an-address-without-provenance"}[Accesses through an address
   without provenance]).
3. The null block, or a block that does not exist: undefined behaviour.
4. A freed block: undefined behaviour.
5. A write to a hidden block, to a dead block (LangRef `c46feed`, "Object Lifetime"), or to a
   read-only block, a constant or a function: undefined behaviour.
6. A range that does not fit in the block: undefined behaviour.
7. An offset misaligned for the alignment the access claims, by the rule of
   {ref "memory-access-one-alignment-rule-over-every-layout"}[One alignment rule over every
   layout], unless an `llvm.ptrmask` anchor aligns the address
   ({name LLVM2Lean.IR.Fixed.alignsFor}`Fixed.alignsFor`): undefined behaviour.
8. A read of a hidden block: `unsupported`, since LangRef states no consequence of the promise.
   Where LLVM's alias analysis treats the call as not accessing the block, as it does for the
   caller's `alloca`s under a call without a `byval` argument, the read is undefined behaviour
   ({ref "readings-tail-callees-reading-the-callers-alloca"}[Tail callees reading the caller's
   alloca]).
9. A read of a dead block whose addresses a live block has taken: `unsupported`, since LangRef
   gives the dead object's poison and a compiled load would read the new object's bytes.

Cases 3 to 9 are {name LLVM2Lean.IR.Mem.check}`Mem.check`. An access of no byte, of a type such as
`{}` or `[0 x i32]`, differs after case 3: case 7 comes next, then cases 4 to 6, and two cases are
`unsupported` ({name LLVM2Lean.IR.Mem.zeroSizeAccess}`Mem.zeroSizeAccess`): an access to a hidden
block that passes the others ({ref "memory-blocks"}[Blocks]), and a store into a function, a label
address or a read-only global other than a `constant` one of address space 0, into which it is UB.
llubi runs such a store as defined unless the IR marks the global `constant`, and the memory
neither lets a write through to a read-only block nor records that mark outside space 0. A read of
a dead block that no block reused passes and reads poison bytes, LangRef's exception for a stack
object outside its lifetime.
Then {name LLVM2Lean.IR.Mem.load}`Mem.load` decodes the bytes it read, and a `store` encodes its
value ({ref "memory-encoding-values-as-bytes"}[Encoding values as bytes]).

The check is one function, rather than a rule per instruction, because everything that moves the
module's bytes calls it: `load` and `store`, the atomic instructions, the memory intrinsics and the
C library functions the semantics runs. One inversion lemma,
{name LLVM2Lean.IR.Mem.check_eq_ok_iff}`Mem.check_eq_ok_iff`, then gives a proof every access rule
at once, as the conditions under which the check succeeds.

The order puts every undefined behaviour LangRef decides before the two `unsupported` reads. A
safety claim rules out both outcomes, but they say different things: `ub` reports a bug in the
program, while `unsupported` says the semantics makes no claim. A read out of bounds of a hidden
block is a bug whatever the promise of `tail` means, and answering `unsupported` there would leave
it unreported ({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]).

Each form of the instruction adds checks around this one:

* Before it, the _effect check_ compares the access with the `memory(...)` limits of the live
  activations: an access they forbid is undefined behaviour, and a read under `memory(write)` of a
  location not yet written reads poison ({ref "attributes-the-effect-check"}[The effect check]).
* Before it, a pointer of an address space other than 0 must reach the space the block lives in,
  and the block must not lie in a space the access's `!noalias.addrspace` metadata excludes;
  either failure
  is undefined behaviour
  ({ref "modules-addrspacecast-and-accesses-through-a-space"}[addrspacecast and accesses through
  a space]). Through space 0 without that metadata the check passes.
* A `volatile` access of a scalar of 1, 2, 4 or 8 bytes, aligned to a multiple of its size or, on
  x86-64, at any alignment, records an event in the trace, then reads an answer of the environment
  oracle, which lets it run as the plain access or ends the run in a trap, as LangRef allows. Other
  sizes, other alignments on another target, and the cases that
  section gives, are `unsupported` ({ref "memory-volatile-accesses"}[Volatile accesses]): among
  them an access to a hidden block, except where LLVM's alias analysis reads the call as not
  accessing the block, where the access is checked as a plain one. A module
  that declares `pthread_create` or targets `nvptx64` is refused if it has any volatile access
  ({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]).
* On one thread, an atomic `load` or `store` is the plain access, with a label that only the
  memory models read
  ({ref "memory-model-atomic-accesses-on-one-thread"}[Atomic accesses on one thread]).
* After it, a `load` is `unsupported` when its value depends on an _unspecified_ byte, one that
  `llvm.va_end` leaves with no value the semantics can choose
  ({ref "memory-reads-of-unspecified-bytes"}[Reads of unspecified bytes]), on address bits the
  program may not observe, such as those of an `unnamed_addr` constant or function or a label
  address ({ref "pointers-addresses-a-program-cannot-observe"}[Addresses a program cannot
  observe]), or on address bits a running call's `captures` keeps private
  ({ref "pointers-address-capture-on-definitions"}[Address capture on definitions]).

A `load` or `store` without `align` takes its type's ABI alignment, as LangRef says (LangRef
`c46feed`, "'load' Instruction", "'store' Instruction"). A `load` or `store` of a type without
a memory layout, such as `<3 x i1>`, whose width is not a whole number of bytes, is
`unsupported`.

## Metadata on a `load`
%%%
tag := "memory-access-metadata-on-a-load"
%%%

A `load` may carry metadata that promises something about the value it reads, and the semantics
holds the program to it. Four kinds make a _leaf_ of the value, the value itself if it is a
scalar or one lane of a vector, poison when it breaks the promise: `!range` (the integer lies in
one of the listed ranges), `!nonnull` (the pointer's address is not 0), `!align` (the pointer's
address is a multiple of the given alignment) and `!nofpclass` (the floating-point value is in
none of the excluded classes). Then `!noundef` makes the load undefined behaviour when any leaf is
poison, so a broken promise on a load that also carries `!noundef` is undefined behaviour, as
LangRef says (LangRef `c46feed`, "'load' Instruction"). {name LLVM2Lean.IR.ValMd}`ValMd` holds the
kinds the semantics reads, and {name LLVM2Lean.IR.ValMd.apply}`ValMd.apply` applies the four poison
kinds, then `!noundef`. A call's result runs the same test, its promises given as attributes
({ref "attributes-a-calls-result-one-combined-check"}[A call's result: one combined check]).

The front end keeps these kinds rather than dropping them, since each is a source of poison or
undefined behaviour that LLVM's optimiser may exploit. Without `!nonnull`, a load that reads null
would be more defined in the semantics than in the program LLVM optimises, and a proof of safety
would say nothing of that program. `!align` is tested on the address this run gives the pointer,
unlike an access's alignment
({ref "readings-alignment-decided-on-the-runs-address"}[Alignment decided on the run's address]).

The front end refuses the kinds whose promise is about memory rather than about the value read:
`!dereferenceable` and `!dereferenceable_or_null` promise that the loaded pointer may be accessed,
`!invariant.load` that the location never changes, `!invariant.group` that accesses through the
same pointer see the same value. The semantics gives them no meaning, and unlike the alias kinds
below they stay in the text a binary is built from, so dropping them would leave out undefined
behaviour that LLVM exploits there: a module that carries one is refused, as is one with a kind
the front end does not know. `!nonnull` and `!align` on a pointer of another address
space are refused too: they test an address, and the semantics does not model the addresses of
other spaces.

Other kinds are dropped. `!nontemporal` is a hint about caches, with no effect on a run. The
alias kinds, such as `!tbaa` and `!noalias`, each only add undefined behaviour, or for
`!tbaa.struct` a choice of the bytes a copy leaves, so dropping them removes behaviours and adds
none. A proof about the module without them holds for a binary built from the text without them,
not for one built from the original, whose back end still reads them; a separate judgement reads
them ({ref "metadata-alias-metadata"}[Alias metadata]).

## One alignment rule over every layout
%%%
tag := "memory-access-one-alignment-rule-over-every-layout"
%%%

A pointer is _`k`-aligned_ when it is a multiple of `k` whatever base address its block gets: the
block's alignment is a positive multiple of `k`, and so is the pointer's offset in it. In the null
block, whose address is 0, the offset must be a multiple of `k`; for a pointer without
provenance, the address itself. {name LLVM2Lean.IR.Mem.alignedAt}`Mem.alignedAt` states the rule,
and it serves every alignment whose failure is undefined behaviour: each access, the `align`
operand bundle of `llvm.assume`, and the alignment of `sret` and `byval` arguments.

The rule judges every placement at once so that alignment, like the check's other undefined
behaviour through a pointer into a block, does not depend on the run's choices. A safety claim must
hold at every oracle anyway ({ref "effects-layer-the-machine-at-every-oracle" (remote := "fvm")}[the
machine at every oracle]). But with a test of this run's address, the interpreter's one run could
pass an access that another placement makes undefined, and a proof would have to reason about where
each block lies. Judged over every placement, alignment follows from the block's `align` and the
offset, neither of which depends on the placement: the interpreter finds a misaligned access
whatever addresses it chose, and a proof needs no fact about addresses. The price is undefined
behaviour that LangRef, read literally, does not have
({ref "readings-alignment-checked-over-every-layout"}[Alignment checked over every layout]).

The `align` attribute and the `!align` metadata are tested on the address this run gives the
pointer instead ({name LLVM2Lean.IR.Mem.alignedRun}`Mem.alignedRun`): their violation gives poison,
and where each block lies is the run's choice, so a run in which another placement misaligns the
pointer is another run, with its own poison. This reading adds no undefined behaviour. The rule
implies that test,
since every block lies at an address its alignment divides, but not the converse. So a proof may
use the rule to meet an `align` attribute, but an `align` attribute does not prove an access
aligned. Suppose a caller passes `ptr align 8 %a`, where `%a = alloca i64, align 4`, and the
callee runs `load i64, ptr %p, align 8`. A run that places `%a` at a multiple of 8 passes the
attribute, yet the load is undefined in every run, since the block's alignment, 4, does not
guarantee 8.

*Example.* `addressOf al` returns the address of an
`alloca [2 x i32], align al`. `alignAt al` stores the `i64` value 7 into such a block, loads it
back as an `i64` at `align 8`, and returns it, so a defined run returns 7:

```lean
/-- The address `main` gets for an `alloca [2 x i32], align al`. -/
def addressOf (al : Nat) : String := s!"
define i64 @main() \{
  %a = alloca [2 x i32], align {al}
  %i = ptrtoint ptr %a to i64
  ret i64 %i
}"

/-- An 8-byte store and load in an `alloca [2 x i32], align al`. -/
def alignAt (al : Nat) : String := s!"
define i32 @main() \{
  %a = alloca [2 x i32], align {al}
  store i64 7, ptr %a, align 4
  %v = load i64, ptr %a, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}"
```

The oracles `answering a` answer every internal choice with `a`, and the placement takes `a` as
the block's address when it can be one, as the first two checks show. The next two run the load
from the `align 4` block at an address that is not a multiple of 8 and at one that is; the last
gives the block `align 8`:

```lean
-- 65540 is 4 more than a multiple of 8; 65536 is a multiple of 8.
#guard runOutcome (addressOf 4) (answering 65540) == "ret 65540"
#guard runOutcome (addressOf 4) (answering 65536) == "ret 65536"
-- The `align 8` load from the `align 4` block, at both addresses.
#guard runOutcome (alignAt 4) (answering 65540) == "ub"
#guard runOutcome (alignAt 4) (answering 65536) == "ub"
-- The block aligned to 8.
#guard runOutcome (alignAt 8) (answering 65536) == "ret 7"
```

The outcome does not depend on the address chosen. At 65536 the load would succeed on any
machine, and the semantics still calls it undefined, since the `align 4` of the `alloca` allows a
placement that misaligns it.

`llvm.ptrmask` breaks the premise that the offset does not depend on the placement: it clears
bits of the address ({ref "intrinsics-general-intrinsics"}[Intrinsic functions, "General
intrinsics"]). After clang's `__builtin_align_down(p, 64)` in a block aligned to 16, the address
is a multiple of 64 on every layout, yet the block's alignment and the offset show only 16. So the
mask records an _anchor_ on its result when the masked address is aligned beyond the block's
alignment on every layout: offset `o` of the block lies at an address `g` divides
({ref "pointers-roots-what-a-pointer-is-based-on"}[Pointers, "Roots: what a pointer is based
on"]). The `align` bundle of `llvm.assume`, `llvm.load.relative` and a volatile access outside the
module's memory accept an address the anchor aligns.

An access whose `align` the anchor gives, though the block's alignment does not, is defined: the
access check reads the block's alignment or the anchor
({name LLVM2Lean.IR.Fixed.alignsFor}`Fixed.alignsFor`). LangRef judges the `align` on "the
alignment of the memory address" (LangRef `c46feed`, "'`load`' Instruction"), and the anchor shows
that address aligned on every layout, so the rule still judges every placement at once. The
access laws and the ownership guard read the anchor as the check does. The anchor reaches loads,
stores, atomics, accesses of no byte and the checks of `sret` and `byval` arguments; the memory
intrinsics check at alignment 1, which the block's alignment alone decides.

# `fence`
%%%
tag := "memory-access-fence"
%%%

On one thread a `fence` changes nothing: it orders the accesses of different threads (LangRef
`c46feed`, "'fence' Instruction"), and a lone thread has none to order. Its ordering and its
scope only label the step for the memory models
({ref "memory-model-accesses-as-labels"}[Accesses as labels]). A target synchronisation scope is
refused by the front end
({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
unordered]).

One rule still reaches a fence on one thread, `nosync`'s. LangRef makes it undefined for a
`nosync` function to synchronise with another thread (LangRef `c46feed`, "Function Attributes"),
and a fence, like an atomic access, may synchronise when its ordering is stronger than `monotonic`
and its scope wider than the thread. Whether it does depends on what the other threads do. So
{name LLVM2Lean.IR.nosyncLate}`nosyncLate` runs at the end of the step while an activation of a
`nosync` function is live. It does nothing unless the module _may run another thread_: it declares
`pthread_create`, targets `nvptx64`, or declares an external function that the semantics runs as
part of the environment, which may start a thread of its own
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]). In such a module
the step is `unsupported` after its own undefined behaviour, and, in a module that spawns, at the
end of the thread's step ({ref "attributes-attributes-across-threads"}[Attributes across
threads]); inside a callback of an external call declared `nosync`, the run ends in `cut` instead
({ref "calls-callbacks-within-the-declared-attributes"}[Callbacks within the declared
attributes]).

# `cmpxchg` and `atomicrmw`
%%%
tag := "memory-access-cmpxchg-and-atomicrmw"
%%%

`cmpxchg` and `atomicrmw` read a location and may write it back in one indivisible step.
LLVM2Lean runs each as one memory operation, {name LLVM2Lean.IR.Mem.rmw}`Mem.rmw`: it checks the
access as a read, reads the value, applies an _update_ to it, and stores the update's value only
if the update asks for a write, the store checking the access as a write. The update is a pure
function of the value read and of the blocks' _fixed fields_, those a block keeps from its
allocation on, such as its address and size, which a `cmpxchg` of pointers reads to compare
addresses. The internal choices an update needs, a `weak` failure or the NaN of an `fadd` or
`fsub`, are drawn before the operation.

The operation is one, rather than a `load` followed by a `store`, because a memory model must see
one update, not two accesses between which another thread could act
({ref "memory-model-atomic-accesses-and-read-modify-writes"}[Atomic accesses and read modify
writes]; what one operation of a memory is, in
{ref "memory-layer-memory-models" (remote := "fvm")}[FVM's memory models]). Where it succeeds, it
is exactly that `load` and, when the update writes, that `store`, so the laws of the two carry
over.

A `!noalias.addrspace` on the instruction is checked inside the operation
({name LLVM2Lean.IR.rmwVia}`rmwVia`): the operation is UB when its block's home space lies in one
of the ranges, as a `load` or a `store` is
({ref "modules-addrspacecast-and-accesses-through-a-space"}[`addrspacecast` and accesses through a
space]). The check runs after the operation's own UB, where a `load` runs it before; both are UB,
so only the reason reported differs.

In `Mem.rmw` the write is checked only when it happens, because LangRef says that a failed
`cmpxchg` "is equivalent to an atomic load" (LangRef `c46feed`, "'cmpxchg' Instruction"). To the
memory, a failed `cmpxchg` is therefore a load: it is defined on a constant, where a successful one
is undefined, as a `store` there is
({ref "readings-failed-cmpxchg-and-cmpxchg-on-poison"}[Failed `cmpxchg` and `cmpxchg` on poison]).

*Example.* `cmpxchgConst cmp` runs a `cmpxchg` on the constant `@g = constant i32 5` that expects
`cmp` and would write 9, and returns the value read:

```lean
/-- A `cmpxchg` on a constant 5, expecting `cmp`; `main` returns the value read. -/
def cmpxchgConst (cmp : Nat) : String := s!"
@g = constant i32 5, align 4

define i32 @main() \{
  %r = cmpxchg ptr @g, i32 {cmp}, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue \{ i32, i1 } %r, 0
  ret i32 %v
}"

#guard runOutcome (cmpxchgConst 5) == "ub"
#guard runOutcome (cmpxchgConst 6) == "ret 5"
```

The two instructions differ only in the value they expect, and so in whether they write; only
the write is checked against the constant.

A `cmpxchg` compares integers by their bits, and pointers by address as `icmp eq` does, with its
exceptions ({ref "conversions-comparisons"}[Comparisons]). Comparing a label address, or a pointer
computed from one, with anything but null is undefined, as LangRef says of `blockaddress`.
Comparing the address of an `unnamed_addr` constant or
function with anything but null is `unsupported`, since the program may not observe that address.
A pointer with an `inrange`
window is `unsupported`, as `icmp` may give poison there. So is a comparison that reads an address
a running function's `captures` keeps private, as `icmp eq` of the same pointers is
({ref "pointers-address-capture-on-definitions"}[Address capture on definitions]).
{name LLVM2Lean.IR.cmpxchgUpd}`cmpxchgUpd` is the update.

A comparison in which the value read or the expected value is poison is `unsupported`: LangRef
does not say whether it succeeds, and no run can both write and not write. A dead block's bytes,
which read as poison, fall in this case; a label address compared with poison stays undefined, as
the previous paragraph says. A poison address, by contrast, is undefined behaviour, as for every
access. The access takes at least the operand's size as its alignment, as LangRef requires of the
pointer.

An `atomicrmw` returns the value read and always writes (LangRef `c46feed`, "'atomicrmw'
Instruction"). Its integer operations compute on the
bits and give poison when either operand is poison, as the instructions `add`, `icmp` and
`select` that compute the same operations would ({name LLVM2Lean.IR.rmwIntUpd}`rmwIntUpd`).
`xchg` writes its operand as it is, poison included. `fadd` and `fsub` are the floating-point
operations without flags, their NaN chosen among LangRef's candidates
({ref "floating-point-nans"}[NaNs]). The `fmax` family (`fmax`, `fmin`, `fmaximum`, `fminimum`,
`fmaximumnum`, `fminimumnum`) is refused, although the semantics runs the intrinsics they are
named after, `llvm.maxnum` and its family.

Four points complete the two instructions:

* An omitted `align` is the operand's size, as LangRef says, unlike the ABI alignment of `load`
  and `store`.
* Under a `memory(write)` limit a read of a location not yet written gives poison while memory
  keeps the old bytes, and so, for a `cmpxchg`, do the bytes of an `initializes` attribute not yet
  written. The instruction would read poison where memory holds a value, which the one memory
  operation does not model, so it is `unsupported`
  ({ref "attributes-reads-before-the-write-are-poison"}[Reads before the write are poison]),
  after the undefined behaviour of the access, checked as a write for an `atomicrmw` and as a read
  for a `cmpxchg`, which writes only if it succeeds.
* A `volatile` one runs as the atomic one after the volatile event. Its checks come before that
  event and judge the access in the same way, as a read for a `cmpxchg`, whose write `Mem.rmw`
  checks once it succeeds: a volatile `cmpxchg` that fails on a constant returns the value read,
  as a plain one does ({ref "memory-volatile-accesses"}[Volatile accesses]).
* Against the `memory(...)` limits of the live activations, a `cmpxchg` counts as a read before
  its comparison, and as a write too once it succeeds, so one that fails under `memory(read)` or
  through a `readonly` parameter is defined ({ref "attributes-the-effect-check"}[The effect
  check]).

## Spurious failure of a weak `cmpxchg`
%%%
tag := "memory-access-spurious-failure-of-a-weak-cmpxchg"
%%%

A `weak` `cmpxchg` may fail even when the comparison matches (LangRef `c46feed`, "'cmpxchg'
Instruction"). Whether it does is an internal choice
({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[internal
choices]), decoded by {name LLVM2Lean.IR.spuriousOf}`spuriousOf`: an odd answer fails, an even
one does not. The decoder is onto both results
({name LLVM2Lean.IR.spuriousOf_onto}`spuriousOf_onto`; what onto means is in
{ref "choice-layer-decoders" (remote := "fvm")}[Decoders]), so a proof at every oracle covers a
spurious failure. The answer 0, the deterministic run's, never fails, so the interpreter's
default run treats a `weak` `cmpxchg` as a strong one. Half of the answers fail, not every
nonzero one: under random answers a `compare_exchange_weak` retry loop then ends, where with
every nonzero answer failing it would almost never succeed.

# `getelementptr`
%%%
tag := "memory-access-getelementptr"
%%%

`getelementptr` computes an address and touches no memory (LangRef `c46feed`, "'getelementptr'
Instruction"). It adds to the pointer's offset the
sum of each index, sign-extended or truncated to 64 bits, times the size of what it indexes,
modulo `2^64`, and keeps the pointer's block. The first index and array elements scale by the
allocation size, vector elements by the store size, as LLVM's code does, and a structure index
adds the field's offset in the layout ({name LLVM2Lean.IR.gep}`gep`). A pointer made from an
integer gets the sum added to its address.

The block is kept because arithmetic keeps provenance
({ref "pointers-provenance-and-address"}[Provenance and address]). A pointer computed past its
object and back again still points into that object, and an access through it is judged on that
block, whatever object happens to lie at the address in between. Without flags any offset is
allowed: the result may point anywhere, and only an access through it is checked.

The flags add promises about the computation, and a broken promise gives poison, never
undefined behaviour, since nothing is accessed. The promises are these, and
{name LLVM2Lean.IR.gepNoOverflow}`gepNoOverflow` tests the overflows of the first:

* With `inbounds`, `nusw` or `nuw`, an index wider than 64 bits keeps its value when truncated,
  and no scaled index or partial sum of the offsets overflows (signed for `inbounds` and `nusw`,
  unsigned for `nuw`).
* With `inbounds` and a nonzero index, the base and every partial sum lie within `[0, size]` of
  the block, one past the end included; a dead or freed block still counts, as LangRef says.
* With `nusw` or `nuw` but not `inbounds`, the address computation does not wrap. That depends on
  the block's address, so it is decided on this run's address, and read only when the result
  leaves the block: inside `[0, size]` it cannot wrap, since every block ends under the target's
  bound. In an address space other than 0 the target numbers the addresses, which the model does
  not hold, so a result that leaves its block is `unsupported` there.

All-zero indices are always in bounds. Into the null block of address space 0, `inbounds` allows
only all-zero indices, since null points to no object; in another space an object may sit at
address 0, so the same `getelementptr` is `unsupported`
({ref "modules-address-spaces-of-a-target"}[Address spaces of a target]).

*Example.* `gepPast fl` computes eight `i16` elements past
an `alloca [4 x i16]` with the flag `fl`, 16 bytes past its start and twice its size, and returns
1 if the result lies 16 bytes past the start, 2 otherwise:

```lean
/-- Eight `i16` past an `alloca [4 x i16]` with the flag `fl`: 1 if 16 bytes past, else 2. -/
def gepPast (fl : String) : String := s!"
define i32 @main() \{
  %a = alloca [4 x i16], align 2
  %r = getelementptr {fl} i16, ptr %a, i64 8
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %r to i64
  %d = sub i64 %j, %i
  %c = icmp eq i64 %d, 16
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}"

#guard runOutcome (gepPast "inbounds") == "ub"
#guard runOutcome (gepPast "nusw") == "ret 1"
```

Under `inbounds` the result is poison, and so are the distance and the comparison: the branch is
undefined. Under `nusw` the promises are that the offsets do not overflow and the address does not
wrap, which hold. Neither
`getelementptr` accesses memory; the poison becomes undefined behaviour only at the branch
({ref "readings-getelementptr-nusw-and-nuw-past-the-object"}[getelementptr nusw and nuw past the
object]).

## `getelementptr inbounds` without provenance
%%%
tag := "memory-access-getelementptr-inbounds-without-provenance"
%%%

A pointer made from an integer by `inttoptr` has an address but no block. For a `getelementptr
inbounds` with a nonzero index off such a pointer, LangRef asks whether the result is in bounds of
the object the pointer is based on (LangRef `c46feed`, "Pointer Aliasing Rules"), which the model
follows only through the one block the address was resolved to
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]).

Two interpretations of LangRef say which object the pointer is based on: the object its integer
was computed from, and, as LLVM reads it, any object whose address a `ptrtoint` exposed before the
cast. The rule is judged against the resolved block, by
{name LLVM2Lean.IR.inboundsNoprov}`inboundsNoprov`, when that block is the only one the address is
based on and the two interpretations agree on it: the address lies strictly inside the block, where
no abutting block can start or end, or the result stays within the block's closed range. The result
is then poison or not, as for a pointer into the block.

Otherwise the step is `unsupported`. An address on a block's boundary may be both the end of that
block and the start of an abutting one whose address was exposed, so a result outside the first
may be in bounds of the second, and no answer would be exact
({ref "readings-the-pointers-an-inttoptr-result-is-based-on"}[The pointers an inttoptr result is
based on]). The address 0 of address space 0 gives poison, as the null block does.

# Coverage and readings
%%%
tag := "memory-access-coverage-and-readings"
%%%

Each construct is _modelled_, _refused_ by the front end, `unsupported` at run time or _dropped_
by the front end, in the words of {ref "semantics-runs-and-outcomes"}[Runs and outcomes].

:::table +header
*
  * construct
  * status
*
  * `alloca`
  * modelled; `inalloca`, `swifterror` and an address space other than 0 refused; refused in a
    module that sets the flag `require-logical-pointer`, which makes `alloca` illegal
*
  * `load`, `store`
  * modelled; a type without a memory layout `unsupported`
*
  * volatile accesses
  * modelled as in {ref "memory-volatile-accesses"}[Volatile accesses]; refused in a module that
    declares `pthread_create` or targets `nvptx64`
*
  * atomic `load` and `store`, `cmpxchg`, `atomicrmw`
  * modelled for integers, pointers and floating-point values of a power-of-two number of bytes
    (`cmpxchg`: integers and pointers), in address space 0; vector and `elementwise` atomics,
    other address spaces and target synchronisation scopes refused
*
  * `atomicrmw` operations
  * the integer operations, `xchg`, `fadd` and `fsub` modelled; the `fmax` family refused
*
  * `cmpxchg` comparisons
  * a label address, or a pointer computed from one, undefined; a poison value read or expected,
    `inrange`, `unnamed_addr` and addresses a running function's `captures` keeps private
    `unsupported`
*
  * `fence`
  * modelled, with no effect on one thread
*
  * `getelementptr`
  * modelled; vector `getelementptr` refused; refused, as a constant too, in a module that sets
    the flag `require-logical-pointer`
*
  * metadata on accesses
  * the value kinds read on `load`; `!noalias.addrspace` read on `load`, `store`, `cmpxchg` and
    `atomicrmw`; `!dereferenceable`,
    `!dereferenceable_or_null`, `!invariant.load`, `!invariant.group` refused; `!nontemporal`
    dropped
:::

Readings with a page of their own: uninitialised bytes read as poison (`alloca`); alignment checked
over every layout, and `!align` decided on the run's address (the alignment rule); a failed
`cmpxchg` and a `cmpxchg` on poison; `getelementptr nusw` and `nuw` past the object; the pointers an
`inttoptr` result is based on; `tail` callees reading the caller's `alloca` (`load` and `store`). An
`alloca` over the stack budget ends in `stackOverflow` rather than undefined behaviour
({ref "memory-the-stack-budget"}[The stack budget]), and a `weak` `cmpxchg` fails on half of the
answers ({ref "memory-access-spurious-failure-of-a-weak-cmpxchg"}[Spurious failure of a weak
`cmpxchg`]).

```lean -show
end LLVM2LeanManual.MemoryAccess
```
