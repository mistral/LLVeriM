import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Memory" =>
%%%
tag := "memory"
%%%

LLVM's memory is a set of allocated objects (LangRef `c46feed`, "Allocated Objects"). A program
reaches an object only through a pointer derived from it; a byte of an object may hold part of a
pointer, or poison, as well as data; and objects end at different times by different means, a stack
object when its function returns, a heap object when it is freed. Some accesses, the volatile ones,
may also touch things outside the program. This chapter explains how LLVM2Lean represents that
memory.

The design keeps every object in a block of its own. A pointer names its block as well as a position
in it, and a byte of memory says what it holds: data with its poison bits, a piece of a pointer, or
nothing defined. A store turns a value into bytes and a load turns bytes back into a value, so a
pointer and its poison survive a trip through memory. One state machine gives every object its
lifetime, a budget bounds the stack, and proofs use laws about the operations instead of unfolding
the memory.

The chapter builds on the outcomes of a run ({ref "semantics-runs-and-outcomes"}[Runs and
outcomes]), the oracle of internal choices ({ref "semantics-oracles"}[Oracles]), poison
({ref "types-and-values-poison"}[Poison]) and the sizes of the data layout
({ref "modules-the-data-layout"}[The data layout]). The instructions that allocate, load and store
are in {ref "memory-access"}[Memory access and addressing operations], what an address is and what a
pointer may reach in {ref "pointers"}[Pointers], and accesses by several threads in
{ref "memory-model"}[The memory model and atomic orderings]. How this memory is an instance of FVM's
generic memory is in {ref "from-fvm-the-memory-as-an-instance-of-the-generic-layer"}[The memory as
an instance of the generic layer]; proofs use it through {ref "program-logic"}[The program logic]
and {ref "ownership"}[Owned memory].

# Blocks
%%%
tag := "memory-blocks"
%%%

An allocated object is a _block_. A block has an identity, the number it gets when it is allocated,
_fixed fields_, set at that moment, and a lifecycle state, which changes. A pointer is a
block and an offset into it ({ref "pointers-provenance-and-address"}[Provenance and address]), so
the object a pointer may reach is its block. Block 0 is the _null block_, of size 0 at address 0,
and the null pointer is block 0 at offset 0.

The fixed fields, {name LLVM2Lean.IR.Fixed}`Fixed`, are the block's size, its guaranteed alignment,
its base address, its kind, the address space it was allocated in, the GPU threads that may access
it, and flags for an `unnamed_addr` constant or function, a label block, a `byval` copy and a block
that begins dead. The kinds are stack (an `alloca`), heap, global, constant (a `constant` or a
global of a read-only space) and function, the kind of a label block too
({ref "modules-globals-functions-and-labels-as-blocks"}[Globals, functions and labels as blocks]). A
heap block also records its _allocator family_ (`malloc`, `new`, `new[]`, their aligned forms, or
the C++ runtime's exception objects), so that a deallocation can check that it matches the
allocation ({ref "memory-lifetime"}[Lifetime]).

The memory state, {name LLVM2Lean.IR.Mem}`Mem`, holds the blocks by identity; the _contents_, a map
from a block and an offset to a byte; a stack of _memory frames_, one per activation of a defined
function, each listing the stack blocks it holds
({ref "memory-frame-ownership-in-one-record"}[Memory frames]); and the stack accounting of
{ref "memory-the-stack-budget"}[The stack budget].

A block identity is what LangRef's first rule about objects needs: a pointer may access an object
only if it is based on it ("Allocated Objects"), and since two objects may sit at adjacent
addresses, or at the same ones once one has died, only an identity says which object a pointer may
reach. The fields are fixed because the objects LLVM recognises never change size ("Allocated
Objects"), and because fixed fields let the memory be one of FVM's _memory models_, whose _rely_
bounds how an operation may change a state besides its bytes: here it adds blocks but, outside GPU
launches, changes no fixed field ({ref "memory-layer-memory-models" (remote := "fvm")}[FVM's manual,
"Memory models"]).

Every access through a pointer into a block goes through one check,
{name LLVM2Lean.IR.Mem.check}`Mem.check`, which loads, stores, the bulk intrinsics and the C
library's built-ins share. A poison pointer and a pointer without provenance are judged before it,
the second against the exposed block that holds its address, where there is one
({ref "pointers-accesses-through-an-address-without-provenance"}[Accesses through an address without
provenance]), and a volatile access outside the module's memory skips it
({ref "memory-volatile-accesses"}[Volatile accesses]). In its tests, a _freed_ block is a heap block
after `free` or `realloc`, or a block of a thread's stack after its `pthread_exit`, a _dead_ one a
stack object outside its lifetime ({ref "memory-lifetime"}[Lifetime]), and a _hidden_ one belongs to
the caller of a running `tail` call, which LangRef says does not touch it
({ref "calls-tail-calls"}[Tail calls]):

1. the null block: UB;
2. a block that does not exist: UB;
3. a freed block: UB;
4. a store to a hidden block: UB;
5. a store to a dead block: UB;
6. a store to read-only memory, a constant or a function: UB;
7. an access out of bounds (offset plus size greater than the block's size): UB;
8. an access misaligned for some address the block may have: UB;
9. a load from a hidden `alloca` when the `tail` call passes no `byval` argument: UB, as LLVM reads
   such a call;
10. a load from any other hidden block: `unsupported`, as LangRef states no consequence;
11. a load from a dead block whose addresses an alive block now occupies: `unsupported`, as LangRef
    gives no rule ({ref "pointers-dead-blocks-whose-addresses-were-reused"}[Dead blocks whose
    addresses were reused]).

A load from a dead block that passes every test reads poison. The order puts the rules that LangRef
decides first, so an access that is undefined for any reason is UB before the semantics refuses it
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]).

An access of no byte, a `load` or `store` of a zero-size type such as `{}` or `[0 x i32]`, meets
rule 8 right after the block's existence, then rules 3, 5, 6 and 7: one past the end is in bounds, a
load from a dead block stays defined, and under rule 6 only a store to a `constant` global of
address space 0 is UB. Such an access touches no byte, and LangRef's rule that an access to an
object that is not alive is undefined ("Object Lifetime") reads two ways when no byte is accessed.
LLVM's optimiser acts on neither reading, deleting such an access or keeping it, and llubi checks it
as a sized one, which decides ({ref "readings-accesses-of-no-byte"}[Accesses of no byte]). LLVM's
code reads an access of no byte to a hidden block as defined, and llubi a store of no byte to a
function, a label address or a global the IR does not mark `constant`; the semantics answers
`unsupported` for both, and for a `constant` global outside address space 0, once those rules pass,
a limit (`zeroSizeAccess`), and rule 11 applies as at any size.

The alignment rule asks more than the run's address: an access is aligned only if the block's
guaranteed alignment and the offset make it aligned wherever the block is placed, so a safety proof
holds at every layout, whatever addresses a run draws
({ref "readings-alignment-checked-over-every-layout"}[Alignment checked over every layout]).

# Bytes
%%%
tag := "memory-bytes"
%%%

A byte of memory, {name LLVM2Lean.IR.Byte}`Byte`, is one of three things: eight data bits with a
mask that makes each bit poison or not; the i-th of the eight fragments of a pointer, with the
address space it was stored at; or an _unspecified_ byte, whose bits the semantics does not choose.
A byte the program never wrote is absent from the contents and reads as
{name LLVM2Lean.IR.Byte.poison}`Byte.poison`, all eight bits poison. LangRef makes uninitialised
memory `undef`; reading it as poison only adds undefined behaviour, which a safety proof can afford
({ref "readings-uninitialised-memory-reads-as-poison"}[Uninitialised memory reads as poison]).

The poison mask is per bit because LangRef's bytes are: each bit of a byte type `bN` is an integer
bit, part of a pointer, or poison (LangRef `c46feed`, "Byte Type"), and a byte copied whole, by
`memcpy` or at a byte type, keeps each bit's kind, where a flag per byte would make a partly defined
byte wholly poison. The load that reads the byte decides what its bits give
({ref "memory-encoding-values-as-bytes"}[Encoding values as bytes]); byte types themselves are in
{ref "types-and-values-byte-types-at-whole-bytes-only"}[Byte types at whole bytes only].

A pointer is stored as eight fragments, rather than as the bits of its address, so that it keeps its
block. A pointer stored and reloaded, copied by `memcpy` or through a byte type, or passed through a
union comes back as the same block and offset. An out-of-bounds pointer laundered through memory
therefore stays out of bounds of its own block. Rebuilt from its address bits instead, it could land
inside a neighbouring block and reach it without UB, which LangRef forbids ("Allocated Objects").

## Reads of unspecified bytes
%%%
tag := "memory-reads-of-unspecified-bytes"
%%%

One operation writes unspecified bytes: `llvm.va_end`, which destroys the 24-byte `va_list` tag of a
variadic function ({ref "calls-variable-arguments"}[Variable arguments]). LangRef says the call
destroys the list ("'`llvm.va_end`' Intrinsic") and C17 lets it modify the tag without saying how
(ISO/IEC 9899:2018, 7.16.1.3), so the tag's bytes afterwards have no value that either text gives. A
store replaces such a byte and a copy carries it as it is.

A load whose value depends on an unspecified byte is `unsupported`, after the access's decided UB.
The value does not depend on it where LangRef makes it poison whatever the byte holds: a poison bit
in the same integer, floating-point or pointer scalar, or, in an integer whose width is not a whole
number of bytes, a nonzero bit over that width in its last byte, an _excess bit_. Padding belongs to
no value, so unspecified padding is never looked at.

These bytes are not read as poison, as uninitialised ones are. LangRef gives uninitialised memory a
value, `undef`, which poison over-approximates; it gives these bytes none, and the semantics claims
none. The laws of {ref "memory-memory-laws-for-proofs"}[Memory laws for proofs] speak of a second
load that reads them as poison at an integer, floating-point or pointer leaf, and agrees with this
one wherever this one succeeds.

# Encoding values as bytes
%%%
tag := "memory-encoding-values-as-bytes"
%%%

A `store` of a value `v` of type `t` writes the bytes `encode t v`, little endian, as many as the
type's store size; a `load` at type `t` reads that many bytes and turns them back into a value with
`decode t`. {name LLVM2Lean.IR.encode}`encode` writes:

- an integer or floating-point value as its bits zero-extended to whole bytes, so the excess bits of
  an `i20` are zero data;
- a poison value as poison bytes;
- a pointer as its eight fragments;
- a vector with its lanes packed and no padding, lane 0 lowest, so sub-byte lanes share bytes;
- an array or a structure with its elements at the data layout's offsets, and the padding between
  them, and after each element up to its allocation size, as poison bytes.

{name LLVM2Lean.IR.decode}`decode` gives a defined integer or floating-point value only when no bit
is poison, no byte is unspecified or a pointer fragment, and the excess bits are zero; otherwise the
value is poison. An integer or floating-point load turns fragments into address bytes before
`decode` ({ref "memory-pointer-bytes-read-as-an-integer"}[Pointer bytes read as an integer]). A
vector of sub-byte lanes is decoded lane by lane, so a poison bit poisons only its own lane, and
padding is skipped.

Loading at the type a value was stored at gives the value back, at every type with a memory layout
({name LLVM2Lean.IR.decode_encode}`decode_encode`). The one exception is a pointer made by
`inttoptr` that still carries what its cast knew, the block its integer came from or the blocks
exposed at the cast
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]): a store writes only its address, so it comes back without them.

Padding is poison because LangRef's `store` fills it with `undef` ("'`store`' Instruction"), and
reading `undef` as poison only adds behaviours
({ref "types-and-values-refinement-of-values"}[Refinement of values]). A global's initialiser is the
exception: its padding is zero, as LLVM's code generator writes it
({ref "readings-padding-of-a-globals-initialiser"}[Padding of a global's initialiser]). An
initialiser that is `undef` or `poison` in every byte leaves every byte of the global poison,
padding and tail included (`encodeInit`): such a value gives no byte,
and LLVM folds a load from the global before it would read the padding.

Sizes and offsets are the data layout's ({ref "modules-the-data-layout"}[The data layout]), and the
bytes are little endian because both targets are
({ref "modules-the-one-supported-target"}[The two targets]). `decode` reads no block's
fixed fields, so the laws of loads and stores hold whatever addresses the blocks have.

Per-bit poison, padding and lanes are easy to misread, so here are three encodings, checked by the
build (`.struct false` is a structure that is not packed, `.bits v m` a byte with data `v` and
poison mask `m`):

```lean -show
namespace LLVM2LeanManual.Memory
open LLVM2Lean.IR
```

```lean
-- `store { i8, i32 } { i8 1, i32 2 }`: three padding bytes after the `i8`, written as poison.
#guard encode (.struct false [.int 8, .int 32]) (.agg [.int 8 (.val 1), .int 32 (.val 2)]) =
  [.ofBits 1, Byte.poison, Byte.poison, Byte.poison, .ofBits 2, .ofBits 0, .ofBits 0, .ofBits 0]
-- `load i16` of two bytes, the second with its lowest bit poison: the whole `i16` is poison.
#guard decode (.int 16) [.ofBits 1, .bits 0 1] = .int 16 .poison
-- `load <2 x i4>` of one byte whose four high bits are poison: only lane 1 is poison.
#guard decode (.vec 2 (.int 4)) [.bits 0x21 0xF0] = .vec [.int 4 (.val 1), .int 4 .poison]
```

Padding is poison byte by byte, the poison mask bit by bit, and a vector of sub-byte lanes lane by
lane: one poison bit makes a whole `i16` poison, but only the lane of a `<2 x i4>` it falls in.

## Pointer bytes read as an integer
%%%
tag := "memory-pointer-bytes-read-as-an-integer"
%%%

An integer or floating-point load of a pointer's bytes reads its address. Each fragment gives byte i
of its own pointer's address, the block's base address plus the offset, wherever the fragment sits.
Unlike `ptrtoint`, it does not _expose_ the pointer: it makes the block available to no integer
later cast back to a pointer. LangRef gives the rule for a byte-type value cast to an integer
("'`bitcast .. to`' Instruction"); the semantics applies it to loads, and to the integer and
floating-point leaves of an aggregate or a vector
({ref "readings-pointer-bytes-read-through-an-integer-leaf"}[Pointer bytes read through an integer
leaf]). {name LLVM2Lean.IR.Fixed.resolveByte}`Fixed.resolveByte` turns each fragment into its
address byte, from the block's fixed fields, before `decode` runs.

Some fragments carry address bits the program may not read, and an integer or floating-point load
that needs them is `unsupported`, unless a poison bit or, for an integer, an excess bit makes its
value poison anyway. Among them, those of a block whose address a program cannot observe
({ref "pointers-addresses-a-program-cannot-observe"}[Addresses a program cannot observe]), those of
a pointer with an `inrange` window, and those of a pointer stored at an address space other than 0,
an address in a numbering the layout does not model
({ref "modules-address-spaces-of-a-target"}[Address spaces of a target]). So is such a load of a
pointer based on a parameter whose `captures` keeps its address private, while its call runs, as
that pointer's conversion to an integer is
({ref "pointers-address-capture-on-definitions"}[Address capture]).

A pointer load is the converse. The eight fragments of one pointer, in order and stored at the
load's address space, give that pointer back; eight data bytes give an address without provenance,
as `inttoptr` does. For any other mix (fragments beside data bytes, out of order, of two pointers,
or stored at another space) LangRef gives an address without provenance, the one the bits spell,
and so does the load: each fragment first gives its address byte, as for an integer load, so the
pointer is the one `bitcast` from a byte type gives
({name LLVM2Lean.IR.loadBytesBy}`loadBytesBy`). A poison bit makes the pointer poison. `ptrtoint`
and comparisons read its address, and an access through it is that of any pointer without
provenance ({ref "pointers-inttoptr-an-address-without-provenance"}[inttoptr]).

Three such loads are `unsupported` instead, unless a poison bit makes the pointer poison
({name LLVM2Lean.IR.Fixed.loadRefusal}`Fixed.loadRefusal`):

- a fragment whose address an integer load could not read either, for the reasons above;
- a fragment of a pointer based on a parameter: its `captures` may keep the address private
  ({ref "pointers-address-capture-on-definitions"}[Address capture]), and a pointer load does not
  carry the clauses of the running calls;
- a pointer leaf of an aggregate or a vector: `decode` reads it without the blocks' addresses.

# Allocation and addresses
%%%
tag := "memory-allocation-and-addresses"
%%%

One primitive, {name LLVM2Lean.IR.Mem.alloc}`Mem.alloc`, makes every block. It takes the new block's
fixed fields and the oracle's answer, and turns the answer into an admissible address for the block
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]). When no
address is admissible the run ends in `oom`, an outcome of kind `exhausted`, which a safety claim
allows. The new block's identity is the number of blocks so far, so identities are never reused,
though addresses are once a block is no longer alive.

Who calls it, for which kind of block, and where each is explained:

:::table +header
*
  * who allocates
  * the block
  * explained in
*
  * `alloca`
  * a stack block, held by the innermost memory frame
  * {ref "memory-access-alloca"}[alloca]
*
  * module initialisation, before the entry function runs
  * a block per global, constant, function and function declaration, and a label block per basic
    block of a definition and per unreachable one whose address `blockaddress` takes
  * {ref "modules-globals-functions-and-labels-as-blocks"}[Globals, functions and labels as blocks]
*
  * `malloc`, `calloc`, `realloc`, `operator new` and the other heap allocators
  * a heap block of the allocator's family, or none if the call fails
  * {ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the
    program], {ref "library-allocations-that-may-fail"}[Allocations that may fail]
*
  * a call with `byval` arguments
  * a stack block per copy, held by no memory frame
  * {ref "attributes-byval-copies"}[byval copies]
*
  * `llvm.stacksave`
  * a stack block of size 0, the token, held by the innermost memory frame
  * {ref "memory-frame-ownership-in-one-record"}[Memory frames]
*
  * `__cxa_allocate_exception`
  * a heap block of the C++ runtime's exception family
  * {ref "calls-the-c-exception-runtime"}[The C++ exception runtime]
:::

LangRef's rules for objects ("Allocated Objects") hold by construction. An object never changes
size: `realloc` makes a new block, copies the bytes and frees the old block, so the old pointers die
with the old identity even when the new block takes the old address, as LangRef requires. An object
is at most as large as the largest signed index, so an `alloca` of 2^63 bytes or more is UB and a
`malloc` of that size returns null.

Identities are never reused so that provenance stays exact: a pointer to a freed block can never
reach a block allocated after it, even at the same address. The identity can be fixed by the order
of allocation because no instruction reads it; the address cannot
({ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal choices]).

# Lifetime
%%%
tag := "memory-lifetime"
%%%

One state machine, {name LLVM2Lean.IR.Live}`Live`, gives every block its lifetime: _alive_, _dead_
or _freed_. A stack block moves between alive and dead under the lifetime markers (next section) and
becomes dead when its memory frame is popped; in this chapter, to _end_ a block is to make it dead.
A heap block becomes freed by `free` or `realloc`, and the blocks of a thread's stack by its
`pthread_exit`; a thread's return pops them dead, as any function's. Globals, constants and
functions stay alive. Freed is final, and every access to a freed block is UB. Dead keeps LangRef's
exception for stack objects ("Object Lifetime"): a load reads poison and a store is UB. Both rules
hold for an access of no byte too ({ref "memory-blocks"}[Blocks]).

One machine serves every kind of block, so the access check's rule for a dead or a freed block is
written once. A memory frame's pop makes its blocks dead, not freed: LangRef marks a stack object
dead again when its function returns ("'`llvm.lifetime.start`' Intrinsic"), so a load through an old
pointer reads poison and a store is UB, as for any stack object outside its lifetime. Why ending a
block breaks no `nofree` is in {ref "attributes-nofree-and-nofreeobj"}[nofree and nofreeobj].

`free`, {name LLVM2Lean.IR.Mem.free}`Mem.free`, judges its pointer in this order:

- poison: UB;
- the null pointer: nothing happens, and the built-in `free`, `operator delete` and `realloc` first
  read every pointer at address 0 as null ({ref "library-the-heap-and-allocator-families"}[Heap
  blocks and allocator families]);
- an address without provenance: nothing at address 0, `unsupported` elsewhere, where the library's
  deallocators have not resolved it to a block or found it UB first
  ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
  integer]);
- a block that does not exist: UB;
- a pointer that is not the start of its block: UB;
- a freed block: UB, a double free;
- any block but a heap block of the deallocator's family: UB.

The last rule is C's and C++'s: `free` of a pointer no C allocation function returned is undefined
(ISO/IEC 9899:2018, 7.22.3.3), and C++ says the same of `operator delete`. For the pairs C++ leaves
open, such as `free` of a block from `operator new`, the C library's `free` and `realloc` and C++'s
`operator delete` answer `unsupported` on the start of a live heap block, so before the last rule
({ref "library-allocator-family-mismatches"}[Allocator family mismatches]).

Three cases that look alike, run on a memory with one memory frame (`malloc` takes the family, size,
alignment, whether it succeeds and the oracle's answer; `alloca` the size, alignment, whether the
block starts dead and the oracle's answer):

```lean
/-- A memory with one memory frame, as inside a function. -/
def m0 : Mem := Mem.empty.pushFrame

/-- The reason of a UB outcome; `"other"` for any other result. -/
def ubWhy {α : Type} : Except Outcome α → String
  | .error (.ub why) => why
  | _ => "other"

-- `p = malloc(8); free(p); load i8, ptr p`
#guard ubWhy (do
  let (p, m) ← m0.malloc .malloc 8 16 true 0
  let m ← m.free .malloc (.val p)
  m.load (.int 8) (.val p) 1) == "use after free"

-- `p = malloc(8); free(p); free(p)`
#guard ubWhy (do
  let (p, m) ← m0.malloc .malloc 8 16 true 0
  let m ← m.free .malloc (.val p)
  m.free .malloc (.val p)) == "double free"

/-- A callee's `alloca` after the callee returned: its state, and an `i32` load from it. -/
def afterReturn : Except Outcome (Live × Val) := do
  let (p, m) ← m0.pushFrame.alloca 4 4 false 0
  let m ← m.popFrame
  return (m.liveOf p.blk, ← m.load (.int 32) (.val p) 4)

/-- The block is dead and the load read poison. -/
def deadAndPoison : Except Outcome (Live × Val) → Bool
  | .ok (.dead, .int 32 .poison) => true
  | _ => false

#guard deadAndPoison afterReturn
```

The callee's `alloca` is dead, not freed, so the load reads poison where a store would be UB.

## `llvm.lifetime.start` and `llvm.lifetime.end`
%%%
tag := "memory-llvmlifetimestart-and-llvmlifetimeend"
%%%

The two markers move an `alloca` of the running function between alive and dead
({name LLVM2Lean.IR.Mem.lifetime}`Mem.lifetime`). `start` makes the block alive and erases its
contents, so they read as poison, also when the block is already alive; `end` makes it dead, and
does nothing to a dead block; a poison operand does nothing. An `alloca` that some `lifetime.start`
uses begins dead: the front end marks it so when it reads the function.

A marker on a pointer without provenance is UB. {ref "front-end-the-checker"}[The checker] already
requires the operand to be an `alloca` of the function or poison, so one kind of block outside the
innermost memory frame can reach a marker: an `alloca` that `llvm.stackrestore` has ended, which
leaves its memory frame's list ({ref "memory-frame-ownership-in-one-record"}[Memory frames]). On it,
`lifetime.end` does nothing, as on any dead `alloca`, and `lifetime.start` is `unsupported`
({name LLVM2Lean.IR.Mem.startRestored}`Mem.startRestored`): LangRef lets a dead object start
again at its old address, and the restore lets a later block take that address, but no text says
whether a popped object may start again, and LLVM's verifier asks only for an `alloca`.
A marker on any other block outside the memory frame is UB.

Each rule is LangRef's ("Memory Use Markers"). The object is dead until a `lifetime.start` that uses
it, alive and uninitialised after `start`, dead after `end` and when its function returns, and it
keeps its address throughout. Erasing the contents at `start` is what "uninitialised" means once
uninitialised memory reads as poison ({ref "memory-bytes"}[Bytes]). A dead block keeps its address
while another may take it, so `start` ends the run in `oom` if an alive block now occupies it, as an
allocation does when no address is admissible
({ref "pointers-admissible-layouts-and-address-reuse"}[Admissible layouts and address reuse]).

The front end refuses two forms ({ref "front-end-what-the-front-end-refuses"}[What the front end
refuses]): the old markers with a size before the pointer, which LLVM upgrades when it reads a
module and the semantics does not, and `llvm.structured.alloca`, an intrinsic the front end does not
know.

## Memory frames
%%%
tag := "memory-frame-ownership-in-one-record"
%%%

A _memory frame_, {name LLVM2Lean.IR.Frame}`Frame`, is what LangRef calls a stack frame, as the
memory sees it: the stack blocks one activation holds, newest first. `alloca` and `llvm.stacksave`
add theirs to the innermost memory frame, and the memory's stack of memory frames alone says which
activation holds which stack block. Popping a memory frame ends exactly its blocks
({name LLVM2Lean.IR.Mem.popFrame_eq_ok}`popFrame_eq_ok`) and gives back every stack byte charged
since it was pushed, the back end's frame included ({ref "memory-the-stack-budget"}[The stack
budget]).

`llvm.stackrestore` ends the memory frame's blocks newer than its token and gives their bytes back.
A token that is poison, has no provenance, belongs to another memory frame, was ended by an earlier
restore, or is no token at all is `unsupported`, since LangRef says only what restoring a value
`llvm.stacksave` returned does ("'`llvm.stacksave`' Intrinsic"). A `byval` copy is held by no memory
frame: the caller makes it before the callee's memory frame exists and ends it when the call ends
({ref "attributes-byval-copies"}[byval copies]).

The list of the blocks each activation holds lives in the memory rather than in the activation's
frame, for two reasons. A jump between basic blocks hands the frame on as a label and arguments
({ref "semantics-a-jump-enters-its-block-at-the-start"}[A jump enters its basic block at the
start]); blocks kept there would travel with every jump, so the frame names its memory frame by its
depth instead. And a return and an unwind leave through the same pop, so an exception cannot leak an
activation's blocks ({ref "calls-how-a-frame-ends-return-or-unwind"}[How a frame ends: return or
unwind]).

# The stack budget
%%%
tag := "memory-the-stack-budget"
%%%

How much stack a run may use is a configuration of the semantics, not a part of the program. The
configuration, {name LLVM2Lean.IR.SemCfg}`SemCfg`, gives an optional budget in bytes, none meaning
unbounded, and a cost model, {name LLVM2Lean.IR.FrameCost}`FrameCost`. A place where the semantics
uses stack and checks that the use stays within the budget is a _charge_, in FVM's term
({ref "machine-layer-a-budget-as-a-parameter" (remote := "fvm")}[FVM's manual, "A budget as a
parameter"]). There are three, and nothing else charges:

- entering a defined function charges the cost of the back end's frame for it;
- an `alloca` charges its cost before its block is placed;
- a call's `byval` copies charge their cost together, to the caller, before the first copy is
  placed.

A call to an external function charges nothing for the back end's frame, as the environment's stack
is not modelled, though its `byval` copies charge the caller; `llvm.stacksave` is free. The memory
counts the bytes charged now and their high-water mark, which only grows; a return and
`llvm.stackrestore` give their bytes back. A charge past the budget ends the run in
{name LLVM2Lean.IR.Outcome.stackOverflow}`stackOverflow`, an outcome of kind `exhausted`, not UB
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]). Each thread has a stack of its own and its
own count ({ref "from-fvm-a-stack-per-thread-over-a-shared-heap"}[What LLVM2Lean takes from FVM, "A
stack per thread over a shared heap"]).

Two cost models come with the semantics. The IR model charges each `alloca` and `byval` copy its
size and the back end's frames nothing, for claims about the IR. The x86-64 model charges each back
end's frame the size the back end reports, the return address and stated extra bytes (pushed
arguments, realignment), and dynamic `alloca`s, for a bound on the compiled program's stack under a
hypothesis on those sizes ({ref "progress-ir-stack-bounds-and-the-machine-stack"}[Termination and
progress, "IR stack bounds and the machine stack"]).

The budget is a reading of LangRef. LangRef makes an `alloca` with insufficient stack UB
("'`alloca`' Instruction"), but how much stack a call uses is the backend's decision, invisible in
the IR, so the rule as stated would make safety depend on numbers no proof about the IR can know.
The semantics makes running out an outcome of kind `exhausted` under an explicit budget instead. A
safety claim either allows it, assuming enough stack, or rules it out for a given budget
({ref "progress-the-safety-claims"}[Termination and progress, "The safety claims"]); the theorems
relating the two are in {ref "progress-stack-budgets"}[Termination and progress, "Stack budgets"].
Charging before placing makes an overflow independent of the layout: an `alloca` too large for any
address overflows a budget it exceeds, and ends in `oom` without a budget.

The interpreter runs without a budget, and its report lists the named assumption `stack-size`, that
the stack never runs out ({ref "limits-assumptions-about-the-environment"}[Assumptions about the
environment]). The chapter runs one program under budgets: four activations of `@f`, each with a
16-byte `alloca`, which the IR model charges 64 bytes.

```lean
/-- `@main` calls `@f(3)`, which recurses down to `@f(0)`: four activations, 16 bytes each. -/
def down : String := "
define void @f(i32 %n) {
entry:
  %p = alloca [16 x i8], align 16
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %rec
rec:
  %m = sub i32 %n, 1
  call void @f(i32 %m)
  br label %done
done:
  ret void
}
define i32 @main() {
  call void @f(i32 3)
  ret i32 0
}"

/-- How a run of `@main` in `src` ends under the configuration `cfg`, at the zero oracle. -/
def ending (cfg : SemCfg) (src : String) : String :=
  match LLVM2Lean.Frontend.elaborateText src with
  | .error _ => "refused"
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f =>
      match LLVM2Lean.IR.runAt cfg m f [] with
      | .ret _ (.ok _, _) => "returns"
      | .ret _ (.error .stackOverflow, _) => "stackOverflow"
      | .ret _ (.error _, _) => "another outcome"
      | .div _ => "diverges"
    | _, _ => "refused"

#guard ending {} down == "returns"
#guard ending { budget := some 64 } down == "returns"
#guard ending { budget := some 63 } down == "stackOverflow"
```

Without a budget and under a budget of 64 bytes the run returns; one byte less, and the fourth
activation's `alloca` overflows.

# Volatile accesses
%%%
tag := "memory-volatile-accesses"
%%%

A volatile `load` or `store` runs as the plain access after two more steps: the run emits a
`sideeffect` event, then takes one answer from the environment, which either lets the run continue
or ends it with `trap`, a defined end and not UB
({ref "semantics-environment-answers-and-their-positions"}[Environment answers and their
positions]). Before them come the checks, in the usual order
({name LLVM2Lean.IR.volatilePre}`volatilePre`).

A pointer _reaches the module's memory_ when it points, with provenance, into an alive block other
than the null block, with the whole access in bounds, and the block is not hidden by a `tail` call
unless LLVM reads the call as leaving it alone: a caller's `alloca` under a call that passes no
`byval` argument ({ref "calls-tail-calls"}[Tail calls]). Such an access gets the full check of
{ref "memory-blocks"}[Blocks]: a volatile store to a constant or to such an `alloca` is UB, and so
is a volatile load from that `alloca`, as LLVM's alias analysis reads the call as not touching it
whatever the access. Any other access is UB only for what its address decides, a poison pointer or
a misalignment. Then come the refusals, each `unsupported`:

- a type other than a scalar of 1, 2, 4 or 8 whole bytes, or, on a target other than x86-64, an
  alignment that its size does not divide ({name LLVM2Lean.IR.volatileOk}`volatileOk`);
- an access while a live activation's `memory(...)` attribute forbids writing _inaccessible memory_,
  the state that no load or store of the module reaches ({ref "attributes-the-effect-check"}[The
  effect check]);
- a pointer outside the module's memory: null, an address without provenance, a freed or dead
  block, any other hidden block (where no pass acts on the hide and llubi ignores `tail`), or an
  access out of bounds.

The rules come from LangRef ("Volatile Memory Accesses", "Pointer Type", and the `mustprogress` and
`memory` attributes). The optimizers must keep the number and order of volatile accesses, so each is
an event of the trace, and a loop that polls one makes progress
({ref "attributes-mustprogress-and-willreturn"}[mustprogress and willreturn]). A volatile access may
trap and may call no code of the module, so the environment answers only continue or trap.

A volatile access may use addresses that are not memory, such as a device's registers, and through
any pointer a plain access may not use it "may have defined behavior (according to the target)"
("Pointer Type"). Outside the module's memory, even in a freed or dead block of the program or past
a block's end, a volatile access may thus be defined on some target, so the semantics refuses it,
also where the plain access would be UB. Likewise whether a volatile access touches inaccessible
memory is the target's, so under an activation that forbids it the semantics cannot tell whether the
promise holds.

The backend may neither split nor merge a volatile access of a width the target supports, so such an
access runs as one plain access; of the others LangRef promises nothing. On x86-64 the alignment
does not matter. LLVM's legalizer splits a load or store for its alignment only when the target does
not allow the misaligned access (`LegalizeDAG.cpp:695-697` for a load, `:522-525` for a store, with
`TargetLoweringBase.cpp:2166-2174`, at `llvmorg-23.1.6`), and the x86 backend allows misaligned
accesses of any size (`allowsMisalignedMemoryAccesses`, `X86ISelLoweringCall.cpp:386-387`). So an
under-aligned volatile scalar of 1, 2, 4 or 8 bytes, such as a field of a packed struct, is one
instruction there and runs. Its declared alignment stays an assumption: an address the `align`
does not divide is UB, as for a plain access. Other targets keep the condition on the alignment.

In a module that declares `pthread_create`, volatile accesses run in every thread. A volatile read
that races with a write reads a value LangRef leaves to the target ("Memory Model for Concurrent
Operations"), and volatile gives no synchronisation across threads. The threaded judgement reads
such a read as poison, as a plain racing read: every value a target returns refines poison, so a
safety claim holds with it, but poison may reach a check the target's value passes, so a module
with a volatile access gets no verdict of undefined behaviour across threads
({name LLVM2Lean.IR.Module.noVolatile}`Module.noVolatile`). The interpreter's `--race-rule`
answers `unsupported` at a racing volatile read, and a plain read racing with a volatile write
reads poison ({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison]). The front
end still refuses a volatile access in a module that targets nvptx64, whose kernels run as launched
threads ({ref "threads-the-machine-as-a-pool-program"}[the thread tests]).

A proof about a module with volatile accesses assumes that no device or asynchronous writer shares
the memory they touch; the interpreter's report marks such a module with the verdict `volatile`
({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]). Volatile
`memcpy`, `memmove`, `memset`, `cmpxchg` and `atomicrmw` are judged the same way without the type
rule, a `cmpxchg`'s access check a read's until it succeeds, since one that fails writes nothing
({ref "intrinsics-standard-c-library-intrinsics"}[Standard C library intrinsics],
{ref "memory-access-cmpxchg-and-atomicrmw"}[cmpxchg and atomicrmw]).

# The memory invariant and its laws
%%%
tag := "memory-the-memory-invariant-and-its-laws"
%%%

The memory invariant, {name LLVM2Lean.IR.Mem.Wf}`Mem.Wf`, is what a function contract assumes of the
memory a call starts from, and what every operation keeps. It has five clauses:

- the null block exists;
- every stored byte lies inside an existing block;
- every block a memory frame holds exists, is a stack block, is not freed and is not a `byval` copy;
- no block is held twice;
- the layout invariant, {name LLVM2Lean.IR.Mem.Placed}`Mem.Placed`: the null block is at address 0;
  every other block is at a non-null, aligned address under the address bound; alive blocks are
  pairwise disjoint; and every block but the newest ends at or under a _mark_, the highest end any
  block had reached when the newest was placed (`Mem.mark`), not the
  bump pointer of {ref "pointers-block-addresses-as-internal-choices"}[Block addresses as internal
  choices], one past the newest block.

Each clause is there because a law or a later step needs it. A byte outside every block would be
inherited by a block allocated later with that identity, which would then not read as poison. That
no block is held twice, and that only stack blocks are held, lets a pop end exactly its own blocks
and no other memory frame's. The layout invariant backs the facts about addresses that proofs use
({ref "pointers-what-a-proof-can-use-about-addresses"}[What a proof can use about addresses]). The
mark makes allocation cheap: an address over every block's end overlaps none, so placing a block
there reads no alive block; the newest is exempt because the mark rises past it only when the next
block is placed.

The empty memory satisfies it, and it is kept at three levels: by one lemma per memory operation, by
every operation of the memory as FVM sees it ({ref "from-fvm-the-laws-of-llvms-memory"}[The laws of
LLVM's memory]), and by a whole call, {name LLVM2Lean.IR.Module.call_wf}`Module.call_wf`: a call
that starts in a memory satisfying it and returns or unwinds ends in one. Under their stated
conditions, a memory frame for the operations that need one and a stored value of the store's type,
the memory operations fail only with UB, `unsupported`, `oom` or `stackOverflow`. They never fail
with the outcome reserved for an ill-formed module, which {ref "front-end-the-checker"}[the checker]
rules out.

## Memory laws for proofs
%%%
tag := "memory-memory-laws-for-proofs"
%%%

The memory's laws are the algebra a proof uses instead of unfolding the memory. Every operation is a
plain function that returns a value or an outcome, so a law is an equation between values, for
`simp` and rewriting, testable on examples by `#guard`. They come in groups:

:::table +header
*
  * group
  * what the laws say
*
  * contents
  * a byte reads back as it was written, and a write elsewhere leaves it unchanged
*
  * access
  * the access check succeeds exactly when the rules of {ref "memory-blocks"}[Blocks] hold
*
  * load and store
  * a load after a store at the same place and type gives the value back; a store leaves other
    blocks and disjoint ranges unchanged; stores to disjoint ranges commute
*
  * allocation
  * a new block is distinct from every existing one, and loads from other blocks keep their values
    under stated conditions
*
  * memory frames
  * a pop ends exactly the blocks the memory frame holds
*
  * lifetime and the heap
  * at a nonzero size, an access to a freed block and a store to a dead one are UB; a load from a
    dead block reads poison
*
  * bulk copies
  * `memcpy` copies the source's bytes, fragments and poison included
:::

There are two loads. The laws speak of {name LLVM2Lean.IR.Mem.load}`Mem.load`, which reads an
unspecified byte, or address bits the model does not give, as poison at an integer, floating-point
or pointer leaf; the semantics runs {name LLVM2Lean.IR.Mem.loadU}`Mem.loadU`, which refuses them
({ref "memory-reads-of-unspecified-bytes"}[Reads of unspecified bytes],
{ref "memory-pointer-bytes-read-as-an-integer"}[Pointer bytes read as an integer]). Where the second
succeeds, the first gives the same value ({name LLVM2Lean.IR.Mem.load_of_loadU}`load_of_loadU`), so
every value a law gives for `load` is the one a run's load gives when it succeeds, and the laws
reach the verification conditions ({ref "program-logic-memory-corollaries"}[Memory corollaries]).
FVM's laws for this memory are built from these
({ref "memory-layer-the-laws" (remote := "fvm")}[FVM's manual, "The laws"]).

Load after store is the law proofs use most. Stated for an `i32`, at any pointer and any memory:

```lean
example (m m' : Mem) (p : PPtr) (x : BitVec 32)
    (h : m.store (.int 32) p (.int 32 (.val x)) 4 = .ok m') :
    m'.load (.int 32) p 4 = .ok (.int 32 (.val x)) :=
  Mem.load_store_same h
```

The law asks nothing of the pointer or the memory: if the store succeeded, the access check passed,
and the load at the same place passes it too. Its one condition, met here without a word, is that
the value carries no pointer made by `inttoptr` that still carries what its cast knew, which a store
reduces to its bare address.

# Coverage and readings
%%%
tag := "memory-coverage-and-readings"
%%%

The status words are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes].

:::table +header
*
  * LangRef heading or construct
  * status
*
  * Allocated Objects
  * modelled for the objects LLVM recognises: blocks of fixed size, `realloc` a new block; an
    `alloca` of 2^63 bytes or more UB; objects that other means make and grow are outside the
    fragment
*
  * Object Lifetime
  * modelled: alive, dead and freed blocks, for accesses of no byte too; a load from a dead block
    whose addresses an alive one took `unsupported`
*
  * Volatile Memory Accesses
  * modelled in the module's memory for a `load` or `store` of a scalar of 1, 2, 4 or 8 bytes,
    naturally aligned or, on x86-64, at any alignment, and for volatile `cmpxchg`, `atomicrmw`,
    `memcpy`, `memmove` and `memset`, unless a live `memory(...)` forbids writing inaccessible
    memory; other volatile accesses `unsupported`; refused in a module that targets nvptx64; in a
    module that spawns, a racing volatile read is poison in the claim, which then gives no verdict
    of undefined behaviour, and `unsupported` under `--race-rule`
*
  * Memory Use Markers: `llvm.lifetime.start`, `llvm.lifetime.end`
  * modelled; `lifetime.start` on an `alloca` that `llvm.stackrestore` ended `unsupported`; the form
    with a size refused
*
  * Memory Use Markers: `llvm.invariant.start`, `llvm.invariant.end`,
    `llvm.launder.invariant.group`
  * refused
*
  * `llvm.structured.alloca` (also as a marker's operand)
  * refused
*
  * the bytes `llvm.va_end` leaves
  * a load whose value depends on one `unsupported`
*
  * an `alloca` with insufficient stack ("'`alloca`' Instruction")
  * `stackOverflow` under a budget, `oom` without one, both of kind `exhausted` (a reading)
:::

Readings whose reasons are in {ref "readings"}[Readings of LangRef]:

- uninitialised memory reads as poison
  ({ref "readings-uninitialised-memory-reads-as-poison"}[Uninitialised memory reads as poison]);
- a global initialiser's padding is zero, unless the initialiser is `undef` or `poison` in every
  byte ({ref "readings-padding-of-a-globals-initialiser"}[Padding of a global's initialiser]);
- pointer bytes read through an integer leaf give the address
  ({ref "readings-pointer-bytes-read-through-an-integer-leaf"}[Pointer bytes read through an integer
  leaf]);
- an access's alignment is judged over every placement of its block
  ({ref "readings-alignment-checked-over-every-layout"}[Alignment checked over every layout]);
- an access of no byte is UB where a sized one would be, as llubi checks it, and `unsupported` in
  a block a `tail` call hides and as a store to a function, a label address or a read-only global
  other than a `constant` of address space 0
  ({ref "readings-accesses-of-no-byte"}[Accesses of no byte]).

Readings whose reasons are in this chapter:

- the pop of a memory frame makes its blocks dead, not freed ({ref "memory-lifetime"}[Lifetime]);
- `free` with a deallocator of another family is UB where C or C++ decides the pairing
  ({ref "memory-lifetime"}[Lifetime]);
- insufficient stack is an outcome of kind `exhausted`, not UB ({ref "memory-the-stack-budget"}[The
  stack budget]);
- a load whose value depends on a byte `llvm.va_end` leaves is `unsupported`
  ({ref "memory-reads-of-unspecified-bytes"}[Reads of unspecified bytes]);
- on an `alloca` that `llvm.stackrestore` ended, `lifetime.end` does nothing and `lifetime.start` is
  `unsupported` ({ref "memory-llvmlifetimestart-and-llvmlifetimeend"}[`llvm.lifetime.start` and
  `llvm.lifetime.end`]);
-  a volatile access: a `load` or `store` runs as the plain access only at native widths, a
  `cmpxchg`, `atomicrmw` or bulk intrinsic at any; every one is `unsupported` outside the module's
  memory, may end in `trap`, and is refused in a module that targets nvptx64; a racing one in a
  module that spawns is `unsupported` under `--race-rule` ({ref "memory-volatile-accesses"}[Volatile
  accesses]).

The named assumption `stack-size` and the report's `volatile` verdict are in
{ref "limits-assumptions-about-the-environment"}[Assumptions about the environment].

```lean -show
end LLVM2LeanManual.Memory
```
