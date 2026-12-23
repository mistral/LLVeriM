import Std.Data.ExtTreeMap
import LLVM2Lean.IR.Outcome
import LLVM2Lean.IR.Memory.Encode
import LLVM2Lean.IR.Memory.Layout
import LLVM2Lean.IR.Target

/-!
# The memory state and its operations (docs: memory, "Blocks"; semantics, "The LLVM frame")

A block memory in the CompCert/Alive2 style: a pointer is a block id and an offset, and every byte
of memory is a `Byte`, so pointers keep their provenance through memory. Every block also has a
base address (`Fixed.addr`, docs: pointers, "Block addresses as internal choices"), drawn from the
internal oracle when it is allocated: each allocation takes the oracle's answer `c` and decodes it
onto the admissible addresses (`Memory/Layout.lean`), `oom` when there is none. `ptrtoint`, pointer
`icmp` and the test of the `align` attribute and `!align` metadata (`alignedRun`) read the address;
accesses never do (they go by block id and offset, and their alignment rule, `alignedAt`, reads no
base address).

* `blocks` is indexed by block id; block `0` is the null block, at address 0, never accessible
  (`check` makes an access to block 0 UB first).
* `contents` maps `(block, offset)` to a byte; an absent key reads as poison (uninitialised memory
  is poison, docs: readings of LangRef, "undef read as poison"). The map is a `Std.ExtTreeMap` under
  the lexicographic order of its keys (`Mem.Contents`): extensional, logarithmic, and evaluable by
  kernel reduction, so a proof by `decide` runs through loads (a hash map's bucket index goes
  through opaque hashing).
* `frames` is the stack of function frames, innermost first. **A frame owns its stack blocks**
  (CompCert `blocks_of_env`, Vellvm, llubi): `alloca` registers its block in the innermost frame
  and `popFrame` ends exactly those blocks (dead, not freed: `endAll`). This is the *one* record
  of frame ownership (docs: memory, "Memory frames"): the machine's function frame
  refers to its memory frame by depth (`frames.length` when it was pushed), so a jump payload stays
  `(label, args)`.
* `used` and `peak` are the stack accounting (docs: memory, "The stack budget"): bytes charged and
  their high-water mark. Charging is `Mem.charge` (`Memory.Budget`): an `alloca`, a frame push and a
  call's `byval` copies (`chargeCopies`, before the copies are placed); `popFrame` and
  `stackrestore` give the bytes back, and so does `Mem.uncharge` (a call's copies, at `fnResume`,
  `releaseCopies`).

Every operation is a function `Mem → … → Except Outcome _`. Plain `Except` keeps the frame laws
equations between concrete values, decidable on examples (`#guard`) and free of monad classes;
the semantics lifts each operation into its monad once (`memRead`, `memWrite` and `liftMem`,
`IR/Sem/State.lean`). UB reasons are `Outcome.ub` strings naming the rule.

**Access rules** (`LangRef c46feed:3815-3840`, `:5550-5558`; docs: memory access and addressing
operations, "load and store"): an access through `p` of `n` bytes at alignment `a` is UB if `p` is
poison, is the address 0 without provenance, points into the null block or a freed block, is a store
to a block hidden by a `tail` call (docs: calls, "Tail calls"), is out of bounds
(`off + n > size`; a wrapped negative offset is out of bounds), or is misaligned for *some* base
address the block may have, by the block's alignment and by a `llvm.ptrmask` anchor of the pointer
alike (`Fixed.alignsFor`: `a ∤ align ∨ a ∤ off`, Alive2 `Pointer::isAligned`, unless the anchor
aligns the address on every layout, `Ptr.maskAligns`). Since every block has an address (docs:
memory access and addressing operations, "One alignment rule over every layout"), this is stricter
than testing the actual address: an access the chosen base happens to align is still UB when
neither the block's alignment nor an anchor guarantees it. That is sound for safety, which
quantifies over every layout. A store is also UB on a dead stack block (`LangRef c46feed:3830-3832`)
and on read-only memory (constants, functions). A load from a dead stack block reads poison bytes; a
load from a block a `tail` call hides is `unsupported` (`hiddenRead`), or UB where LLVM reads the
hiding call as not accessing the block (an IR `alloca` of the hidden frame, the call without a
`byval` argument: `BlockMeta.noModRef`, `tailAllocaMsg`), tested after the rules it does not decide.
An access through a pointer without provenance (`noprov`, docs: pointers, "Accesses through an
address without provenance") is resolved before it reaches `Mem`, by exposure at the cast: a block
that holds its address, whose address was exposed before the cast and that also holds the cast's
address, resolves it; one that holds it but was not exposed before the cast (never, or only after
it) makes it UB (`PPtr.resolveR`, `IR/Sem/Resolve.lean`; ledger row R36). A pointer the semantics
leaves unresolved reaches `noprovAccess`: a holder that does not hold the cast's address, a pointer
without a stamp (read back from memory) whose block is exposed now, a block a live parameter's
shadow sits on, a data-flow contributor into it that carries a root, an address no block of the
module holds: UB where the
address alone decides (null, misaligned, a range that wraps), else `unsupported`.
-/

namespace LLVM2Lean.IR
open FVM

/-- Heap allocator families (LLVM `MemoryBuiltins.cpp:69-101`; docs: library functions, "Heap blocks
and allocator families"): memory must be released by its family's deallocator; a mismatch is UB at
`Mem.free` (stricter than llubi and Alive2), and the C library answers `unsupported` first for the
pairs C++ leaves open (`Libc.cxxUnsettled`). `exc` is the C++ runtime's exception objects
(`__cxa_allocate_exception`, `Sem/Eh.lean`), which only the runtime releases: no program deallocator
matches it. `lib` is the C library's own objects: the `errno` object of a thread other than the
initial one (C17 7.5p2, thread storage duration; `initStep`, `IR/Concurrency/Thread.lean`), which
the thread's end releases (`StG.errnoOwn`): no program deallocator matches it either. `libRO` is
the C library's own objects the program may read but not write (`BlockMeta.readOnly`): the message
a `strerror` call returns (C17 7.24.6.2p4: "The array pointed to shall not be modified by the
program"), which the next call releases (`Libc.execLibState`); no program deallocator matches it. -/
inductive Fam where
  | malloc | new | newArr | newAligned | newArrAligned | exc | lib | libRO
  deriving DecidableEq, Repr

/-- What allocated a block. `const` is a constant global, `func` a function's zero-size block
(docs: calls, "Function pointers and code blocks"). -/
inductive Kind where
  | stack | heap (f : Fam) | global | const | func
  deriving DecidableEq, Repr

/-- The lifecycle of a block (docs: memory, "Lifetime"): `alive ⇄ dead` for stack blocks via
`lifetime.*`; dead at a stack end (a frame's pop, `llvm.stackrestore`, a `byval` copy's end:
`endAll`), which is not a free; `freed` for good by a deallocation (`Mem.free`: `free`,
`operator delete`, the C++ runtime's release of an exception object), `realloc`, and `pthread_exit`,
which frees the thread's stack (`freeAll`). -/
inductive Live where
  | alive | dead | freed
  deriving DecidableEq, Repr

/-- **Who may access a block** (docs: threads and GPU launches, "The regions of a launch's memory"):
every thread, the threads of one group of a GPU launch (a CTA, CUDA's thread block), or one thread
of a launch. Outside a launch every block is `all`. A launch allocates one block per group for each
shared (space 3) global and for its dynamic shared memory, of region `group g`. In PTX a thread
reaches its group's shared memory and its own local memory only, through any space, generic included
(the generic address of another group's shared variable or another thread's local one names this
thread's own window), so LLVM gives such an access no meaning.

A launched thread's local memory is of two kinds. Its `alloca`s keep region `all`: the region check
knows another thread's `alloca` from the stacks (`foreignStack`), since in a pool each thread holds
its own frames, so the allocation site needs no thread place and a block revived by
`lifetime.start` keeps its owner. Its `byval` copies, which no frame owns, are of region
`thread t`: the launch's heap gives the region when it makes the copy (`IR/Gpu/Region.lean`). -/
inductive Region where
  /-- Every thread. -/
  | all
  /-- The threads of group `g`, numbered row-major over the launch's grid (`Dims.linear`). -/
  | group (g : Nat)
  /-- Thread `t`, numbered row-major over the whole launch. -/
  | thread (t : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **A thread's place in a launch, as the regions see it**: the index of its group and its own
index, both over the whole launch. -/
structure Place where
  /-- The group's index over the grid. -/
  group : Nat
  /-- The thread's index over the launch. -/
  thread : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The region admits a thread at place `w` (`none`: a thread outside a launch, which only `all`
admits). -/
def Region.admits : Region → Option Place → Bool
  | .all, _ => true
  | .group g, some w => w.group == g
  | .thread t, some w => w.thread == t
  | _, none => false

@[simp] theorem Region.admits_all (w : Option Place) : Region.all.admits w = true := by
  cases w <;> rfl

/-- **The fields of a block fixed when it is allocated** (docs: memory, "Blocks"): what the block
is, as opposed to its lifecycle (`BlockMeta`'s other fields). Every one is an argument of the
allocation (`Mem.alloc`) and none changes afterwards, so the rely on the global part keeps them
(`MemInst.stat` is this record, `MemInst.GRel`) and every read of them is settled
(`MemInst.settled_statRd`). The one exception is `region`, which a GPU launch's `byval` copy gets
after its allocation (`claimCopy`, `IR/Gpu/Region.lean`). -/
structure Fixed where
  size : Nat
  /-- The guaranteed alignment of the block's base address, in bytes (a power of two). -/
  align : Nat
  /-- The block's base address (docs: pointers, "Block addresses as internal choices"), fixed when
  the block is allocated: a revived alloca keeps it (`LangRef c46feed:24671-24672`), a freed block's
  pointers still compare by it. -/
  addr : BitVec 64
  kind : Kind
  /-- The block's home address space: the space the IR allocated it in (a global's `addrspace`;
  `alloca`, the heap and code in space 0). An access or a cast through a space other than 0
  reaches the block only if it is this one (`AddrSpace.reaches`, `Mem.spaceCheck`, `Mem.castAS`);
  `!noalias.addrspace` reads it (`IR/Target.lean`). -/
  space : AddrSpace := 0
  /-- Who may access the block (`Region`): `all` but for the per-group and per-thread blocks of a
  GPU launch. Read by the region check of the content requests (`Mem.regionCheck`,
  `IR/Gpu/Region.lean`). A group's block gets its region when it is allocated (`allocShared`); a
  launched thread's `byval` copy gets `thread t` right after (`claimCopy`). -/
  region : Region := .all
  /-- An `unnamed_addr` constant or function (LangRef): it may share its address with an equal
  constant (or function), or have several, so its address is not observable (given by module
  initialisation, `allocGlobal`/`allocFunc`; `ptrIcmp`, `ptrtoint` and integer loads of its
  pointers do not read it). -/
  unnamed : Bool := false
  /-- A label address (`blockaddress`): defined only as an `indirectbr` operand or compared with
  null, and its bits may not be inspected (LangRef `blockaddress`, `LangRef c46feed:5620-5627`).
  Given by module initialisation (`allocFunc`); `ptrIcmp`, `ptrtoint` and integer loads of its
  pointers do not read its address. -/
  label : Bool := false
  /-- A `byval` copy (`allocCopy`), owned by no frame: the only kind of block `freeCopy` ends
  (dead, not freed; `MemInst.freeCopyRun`). The guard of its end reads the copy's record and no
  stack: with a stack per thread, a thread's `freeCopy` cannot end another thread's alloca,
  whatever the stacks (docs: what LLVM2Lean takes from FVM, "The joint invariant of the shared part
  and a stack"). The frame clauses of `Wf` keep it `false` on every block a frame owns. -/
  copy : Bool := false
  /-- The block was allocated dead: an `alloca` some `lifetime.start` uses (`Mem.alloca`'s
  `startsDead`, `LangRef c46feed:12338-12339`). -/
  startsDead : Bool := false
  deriving DecidableEq, Repr

/-- **Per-block metadata**: the fields fixed at allocation (`Fixed`, read as `k.size`, `k.addr`, …)
and the block's lifecycle: its state, the `tail`-call mask and the escape flag. -/
structure BlockMeta extends fixed : Fixed where
  live : Live
  /-- Inaccessible while its frame's function is suspended in a `tail` call
  (`LangRef c46feed:14193-14200`; docs: calls, "Tail calls"): set and cleared by the call step
  (`setFrameHidden`). -/
  hidden : Bool := false
  /-- Hidden by a `tail` call that LLVM's alias analysis reads as not accessing the block: an IR
  `alloca` of the hidden frame, the call without a `byval` argument (BasicAA's `NoModRef`, docs:
  calls, "Tail calls"). Set with the hide and cleared with the reveal (`setNoModRef`,
  `IR.hideFrame`); read only while the block is `hidden`, by an access's check: a load there is UB
  rather than `hiddenRead`. -/
  noModRef : Bool := false
  /-- Unknown code may access the block (docs: calls, "Escape: what the environment can reach");
  read by the environment, by no memory access. -/
  escaped : Bool := false
  deriving DecidableEq, Repr

/-- The null block: zero-sized and never accessible (`LangRef c46feed:3849`, null is "associated with
no address"). -/
def BlockMeta.null : BlockMeta := { size := 0, align := 1, addr := 0, kind := .const, live := .alive }

/-- The address range of a block. -/
def BlockMeta.range (k : BlockMeta) : Layout.Range := ⟨k.addr.toNat, k.size⟩

/-- Constants, functions and the C library's read-only heap blocks (`Fam.libRO`) are never written
by the program. -/
def BlockMeta.readOnly (k : BlockMeta) : Bool :=
  k.kind == .const || k.kind == .func || k.kind == .heap .libRO

/-- `BlockMeta.readOnly` on the fixed fields: constants, functions and the C library's read-only
heap blocks are never written by the program. -/
def Fixed.readOnly (k : Fixed) : Bool :=
  k.kind == .const || k.kind == .func || k.kind == .heap .libRO

/-- **A `constant` global's block in space 0**: the read-only blocks llubi makes constant, which a
store of no byte may not name (`zeroUB`). llubi makes only a global the IR marks `constant` constant
(`tools/llubi/lib/Context.cpp:68` at `llvmorg-23.1.6`): not a function or a label address
(`:29-34`, `:45`; `readOnly`'s `.func`), nor a global of a target's read-only space the IR leaves
writable, which the front end allocates `.const` with the `constant` ones
(`Module.readOnly_isConst`, NVPTX's space 4). Space 0 is never read-only (`Target.uniform`), so there `.const` is the IR's
`constant`, or one of the start link's `envp` strings, which C forbids writing
(`Libc.startVec`) and llubi's empty environment never holds; in another space it may not be, and
a `constant` global there is left out too, so that no store llubi runs as defined is UB here. -/
def Fixed.constant (k : Fixed) : Bool := k.kind == .const && k.space == 0

theorem Fixed.readOnly_of_constant {k : Fixed} (h : k.constant = true) : k.readOnly = true := by
  cases hk : k.kind <;> simp_all [Fixed.constant, Fixed.readOnly]

theorem BlockMeta.readOnly_eq (k : BlockMeta) : k.readOnly = k.fixed.readOnly := rfl

/-- A function's memory frame. -/
structure Frame where
  /-- The stack blocks this frame owns, newest first: its allocas and `stacksave` tokens. The
  `byval` copies of its arguments are owned by no frame: the caller makes them before the callee's
  frame exists and ends them when the call ends (`allocCopy`, `freeCopy`); the stack notes them with
  the caller's depth meanwhile (`Mem.copies`); a `tail` call hides them with the frame
  (`IR.hideFrame`). -/
  blks : List BlockId := []
  /-- `Mem.used` when the frame was pushed, restored by `popFrame`. -/
  usedAt : Nat
  /-- The frame's live `stacksave` tokens, newest first, with `Mem.used` when each was taken. -/
  saves : List (BlockId × Nat) := []
  deriving DecidableEq, Repr

/-- **The order of memory keys** `(block, offset)`: by block, then by offset (`lexOrd`). Its
`TransCmp` and `LawfulEqCmp` instances are the core library's for `lexOrd`. -/
abbrev Mem.keyCmp : BlockId × Nat → BlockId × Nat → Ordering :=
  (lexOrd : Ord (BlockId × Nat)).compare

/-- **The byte store** of a memory: a byte per `(block, offset)`, absent where nothing was stored.
A tree map rather than a hash map so that kernel reduction evaluates its lookups. -/
abbrev Mem.Contents := Std.ExtTreeMap (BlockId × Nat) Byte Mem.keyCmp

/-- **The key of a condition variable's wait queue**: the object's block and offset. -/
abbrev CondKey := BlockId × BitVec 64

/-- **The condition variables' wait queues**, as the heap holds them (`Heap.queues`): the waiters
at each key that has any, oldest first; the threads a signal has woken that have not resumed; the
threads whose wait is timed. A finite form of FVM's `FVM.SyncObjects.QueueState` (`CondQueues.state`
and `CondQueues.ofState`, `IR/Concurrency/ThreadLib.lean`), so that a memory keeps its decidable
equality (`Progress/CfgEq.lean`).
Shared state; no instruction reads or writes it, only the thread library's condition waits and
signals (`syncQueues`). -/
structure CondQueues where
  /-- the waiters at each key that has any, oldest first -/
  waiting : List (CondKey × List (List Nat)) := []
  /-- woken by a signal, not yet resumed -/
  woken : List (List Nat) := []
  /-- the threads whose wait may end by a timeout -/
  timed : List (List Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- The memory state. -/
structure Mem where
  blocks : Array BlockMeta
  contents : Mem.Contents
  /-- Function frames, innermost first. -/
  frames : List Frame
  /-- Stack bytes currently charged (docs: memory, "The stack budget"). -/
  used : Nat := 0
  /-- Ghost high-water mark of `used`. -/
  peak : Nat := 0
  /-- **The address mark below the newest block**: every block but the newest ends at or below it
  (`Marked`). With the newest block's end it gives the layout's high-water mark (`hwm`), which
  only grows: each allocation raises the mark to the old high-water mark (`newBlock`). Allocation
  and `lifetime.start` read it to decide the bump-pointer case without the alive ranges (`place`,
  `NewestVacant`). A memory built without allocations starts at `2 ^ 64`, above every address,
  where it decides nothing. -/
  mark : Nat := 2 ^ 64
  /-- **The `byval` copies of the pending calls**, newest first, each with the frame count when it
  was made: the depth of the frame that made it, the caller, which owns it until the call ends
  (`Stack.noteCopy` after `allocCopy`; `Stack.dropCopy` at `freeCopy`). A thread's exit ends the
  copies of its suspended calls with their frames (`freeThreadStack`). Thread state, part of the
  stack (`Stack`): the shared heap's operations leave it alone. -/
  copies : List (Nat × BlockId) := []
  /-- **The condition variables' wait queues** (`CondQueues`): shared state, part of the heap
  (`Heap`), which only the thread library's condition waits and signals touch. -/
  queues : CondQueues := {}
  /-- **The joins in progress** (`joinNote`, `IR/Concurrency/ThreadLib.lean`): each a joining
  thread and the thread it joins, as pool ids (`Tid`), from the step that blocks the join to the
  step that returns from it. Shared state, part of the heap (`Heap`), which only `pthread_join`
  touches. -/
  joins : List (List Nat × List Nat) := []

/-- **The layout constants of a target** (`Layout.Cfg`): the end of the address range blocks
occupy, and the alignment `malloc` guarantees.

* x86-64 Linux: a process's addresses lie below `2 ^ 47` with four-level paging, the default
  (user space ends one page below `2 ^ 47` [recalled]). Under five-level paging a process gets
  addresses up to `2 ^ 56` only by asking `mmap` for one above `2 ^ 47` [recalled], which no
  instruction of the semantics does. `malloc` aligns to `alignof(max_align_t)`, 16.
* NVPTX (64-bit): under unified addressing the generic addresses of device memory are taken from
  the host process's range, so the host's bound applies (x86-64 here) [inferred]; device `malloc`
  aligns to 16 [recalled].

**The bound is the target's address-space assumption** (`target` in the safety judgement's list,
`IR/Concurrency/Safety.lean`): no block is placed at or above it, so the layouts a safety theorem
quantifies over are the target's. Without it a block could sit at `2 ^ 63` or above, where its
address has the sign bit set and `icmp samesign` against a small integer (null, a boxed scalar) is
poison: a branch on it would be UB that no run of the target has. The bound only removes layouts
the target never produces. -/
def Target.layout : Target → Layout.Cfg
  | .x86 => { top := 2 ^ 47, maxAlign := 16 }
  | .nvptx => { top := 2 ^ 47, maxAlign := 16 }

/-- The block offsets in `[0, size)` that the bytes `[st, st + len)` cover, modulo `2^64`
(pointer arithmetic wraps; `st < 2^64`, so only the shifts `-2^64, 0` can meet the block):
`(start, count)` runs. -/
def initializesRuns (size st len : Nat) : List (Nat × Nat) :=
  [-(2 ^ 64 : Int), 0].filterMap fun sh =>
    let s : Int := max 0 ((st : Int) + sh)
    let e : Int := min (size : Int) ((st : Int) + sh + len)
    if s < e then some (s.toNat, (e - s).toNat) else none

namespace Mem

/-- **The layout the memory places blocks with**: every supported target's (`Target.layout_eq`),
so the memory does not carry its target. A target with other constants needs the memory to carry
them. -/
def layout : Layout.Cfg := Target.x86.layout

theorem _root_.LLVM2Lean.IR.Target.layout_eq (T : Target) : T.layout = layout := by cases T <;> rfl

/-- Block addresses fit 64 bits. -/
theorem layout_top_le : layout.top ≤ 2 ^ 64 := by decide

/-- A block's address has its sign bit clear: it lies below `2 ^ 63`. -/
theorem layout_top_le_sign : layout.top ≤ 2 ^ 63 := by decide

/-- The initial memory: only the null block. -/
def empty : Mem := { blocks := #[BlockMeta.null], contents := ∅, frames := [], mark := 0 }

instance : Inhabited Mem := ⟨empty⟩

/-- The metadata of block `b`, if it exists. -/
def meta? (m : Mem) (b : BlockId) : Option BlockMeta := m.blocks[b]?

/-- The lifecycle state of `b`; a block that does not exist counts as freed. -/
def liveOf (m : Mem) (b : BlockId) : Live := ((m.meta? b).map (·.live)).getD .freed

/-- **The fixed fields of block `b`** (`Fixed`), if it exists: the answer of the record request
`fixedOf` (`IR/Sem/Access.lean`). A heap that encodes them in the block id decodes them from
`b`. -/
def fixedOf (m : Mem) (b : BlockId) : Option Fixed := (m.meta? b).map (·.fixed)

/-- **What a block's liveness says**: its lifecycle state (`Live`: alive, dead
outside its lifetime, or freed), whether a `tail` call hides it, for a dead block, whether an
alive block has taken some of its addresses (`reused`; then a load from it is `unsupported`,
`reusedRead`), and whether the hide is one LLVM reads as the call not accessing the block
(`BlockMeta.noModRef`; then a load from it is UB). The answer of the record request `liveOf`
(`IR/Sem/Access.lean`). -/
structure Liveness where
  live : Live
  hidden : Bool := false
  reused : Bool := false
  noModRef : Bool := false
  deriving DecidableEq, Repr

/-- The fixed fields of the block a pointer points into (`fixedOf`); `none` for a pointer without
provenance and for poison. -/
def fixedP (m : Mem) : PPtr → Option Fixed
  | .val q => m.fixedOf q.blk
  | _ => none

/-- The byte at offset `o` of block `b`; absent bytes are poison. -/
def byteAt (m : Mem) (b : BlockId) (o : Nat) : Byte := m.contents.getD (b, o) Byte.poison

/-- `n` bytes from offset `o` of block `b`. -/
def readBytes (m : Mem) (b : BlockId) (o n : Nat) : List Byte :=
  (List.range n).map fun i => m.byteAt b (o + i)

/-- Write `bs` from offset `o` of block `b`, no checks. -/
def writeList (c : Contents) (b : BlockId) : Nat → List Byte → Contents
  | _, [] => c
  | o, x :: xs => writeList (c.insert (b, o) x) b (o + 1) xs

/-- Forget `n` bytes from offset `o` of block `b`: they read as poison again. -/
def eraseRange (c : Contents) (b : BlockId) : Nat → Nat → Contents
  | _, 0 => c
  | o, n + 1 => eraseRange (c.erase (b, o)) b (o + 1) n

/-- Write bytes into a block, no checks. -/
def writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) : Mem :=
  { m with contents := writeList m.contents b o bs }

/-- Update the metadata of block `b`. -/
def modifyMeta (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) : Mem :=
  { m with blocks := m.blocks.modify b f }

/-- Mark block `b` as a `byval` copy (`Fixed.copy`; `allocCopy`). -/
def markCopy (m : Mem) (b : BlockId) : Mem := m.modifyMeta b fun k => { k with copy := true }

/-- Give block `b` the region `r` (`Fixed.region`) after its allocation: a launched thread's claim
of its `byval` copy (`claimCopy`, `IR/Gpu/Region.lean`). A group's block gets its region at
allocation instead (`alloc`'s `region`). -/
def setRegion (m : Mem) (b : BlockId) (r : Region) : Mem :=
  m.modifyMeta b fun k => { k with region := r }

/-- The region of block `b`; a block that does not exist is `all`, as no access reaches it
(`check` makes it UB). -/
def regionAt (m : Mem) (b : BlockId) : Region := ((m.meta? b).map (·.region)).getD .all

/-- **Block `b` is a stack block outside this memory's frames**: an `alloca` (kind `stack`, not a
`byval` copy, which no frame owns), not freed (`check` makes that access UB), that no frame of this
memory owns. In a pool each thread holds its own stack (`frames`, `IR/Concurrency/Thread.lean`), so
an alive `alloca` outside it is another thread's; a dead one is another thread's, or one of the
running thread's own that a stack end left dead (`endAll`: a frame's pop, `llvm.stackrestore`),
which no frame owns any more (`endedStack`). In a GPU launch another thread's `alloca` is PTX
local memory, which another thread's generic address names in this thread's own window. -/
def foreignStack (m : Mem) (b : BlockId) : Bool :=
  match m.meta? b with
  | some k =>
    k.kind == .stack && !k.copy && k.live != .freed && !m.frames.any (·.blks.contains b)
  | none => false

/-- **Block `b` is a dead `alloca` outside this memory's frames** (`foreignStack`, dead): the
running thread's own, which a stack end left dead (a load from it reads poison,
`LangRef c46feed:3830-3832`), or another thread's, popped or outside its lifetime. The memory does
not record which thread a block belongs to. -/
def endedStack (m : Mem) (b : BlockId) : Bool := m.foreignStack b && m.liveOf b == .dead

/-- **The region check** of an access by a thread at place `w` to block `b`: UB unless the block's
region admits the thread (`Region.admits`), and, for a thread of a launch, UB on another thread's
alive `alloca` (`foreignStack`, alive). A dead `alloca` outside the thread's frames
(`endedStack`) passes: a store to it is UB whoever owns it (a stack object outside its lifetime,
`check`), and a load from it is `unsupported` after the request's own checks (`endedRead`,
`IR/Gpu/Region.lean`). What runs it is the launch's heap (`IR/Gpu/Region.lean`), on every content
request. -/
def regionCheck (m : Mem) (w : Option Place) (b : BlockId) : Except Outcome Unit :=
  if !(m.regionAt b).admits w then
    .error (.ub "access to a block of another group's or another thread's region of the launch")
  else if w.isSome && m.foreignStack b && m.liveOf b == .alive then
    .error (.ub "access to another thread's stack in a GPU launch")
  else .ok ()

/-- **An access in a GPU launch to a dead `alloca` outside the thread's frames** (`endedStack`),
which the request's own checks let pass: the thread's own `alloca` that a stack end left dead
reads poison (`LangRef c46feed:3830-3832`), another thread's is local memory the access cannot
reach (UB), and the memory does not record which thread a block belongs to, so the answer is
`unsupported`. A store to such a block never gets here: it is UB whoever owns it (`check`). -/
def endedRead : Outcome :=
  .unsupported "access in a GPU launch to a dead alloca outside the thread's frames: its own \
    popped alloca (poison) or another thread's (UB)"

/-- Every block is of region `all`: every memory outside a GPU launch. -/
def unscoped (m : Mem) : Bool := m.blocks.all (·.region == .all)

/-- Move block `b` to lifecycle state `l`. -/
def setLive (m : Mem) (b : BlockId) (l : Live) : Mem := m.modifyMeta b fun k => { k with live := l }

/-- Free every block of a list. -/
def freeAll (m : Mem) (bs : List BlockId) : Mem := bs.foldl (fun m b => m.setLive b .freed) m

/-- **End every block of a list**: each becomes dead, not freed. A stack end (a frame's pop, a
`llvm.stackrestore`, the end of a `byval` copy) ends the lifetime of the stack objects it releases
and is not a free: a load through an old pointer reads poison and a store is UB, as for a stack
object outside its lifetime (`LangRef c46feed:3830-3832`); a dead block occupies no address
(`occupied`). Only a thread's end frees its stack (`freeAll`, POSIX `pthread_exit`). -/
def endAll (m : Mem) (bs : List BlockId) : Mem := bs.foldl (fun m b => m.setLive b .dead) m

/-- **The layout's high-water mark**: no block ends above it (`Marked.le_hwm`). It is the mark
below the newest block raised to the newest block's end, so reading it reads one block. -/
def hwm (m : Mem) : Nat :=
  match m.blocks.back? with
  | some k => max m.mark (k.addr.toNat + k.size)
  | none => m.mark

/-- Append a block; its id is the old number of blocks, so ids are never reused. The mark below
the new block is the old high-water mark. -/
def newBlock (m : Mem) (k : BlockMeta) : Ptr × Mem :=
  (⟨m.blocks.size, 0, []⟩, { m with blocks := m.blocks.push k, mark := m.hwm })

/-- **`newBlock` reading the high-water mark first** (compiled code only, `newBlock_eq_newBlockIP`).
`newBlock` reads the mark after extending the block records, so compiled code keeps the memory,
hence its old records, alive across the extension and copies them; read first, the records of a
memory held once are extended in place. -/
def newBlockIP (m : Mem) (k : BlockMeta) : Ptr × Mem :=
  let h := m.hwm
  (⟨m.blocks.size, 0, []⟩, { m with blocks := m.blocks.push k, mark := h })

@[csimp] theorem newBlock_eq_newBlockIP : @newBlock = @newBlockIP := rfl

/-! ## Addresses (docs: pointers, "Block addresses as internal choices") -/

/-- The address of a pointer: its block's base address plus its offset, modulo 2⁶⁴ (`none` for a
block that does not exist). The null block is at 0. -/
def addrOf (m : Mem) (p : Ptr) : Option (BitVec 64) := (m.meta? p.blk).map (·.addr + p.off)

/-- The address of a pointer from its block's fixed fields (`fixedOf`), as a heap's record request
answers them. -/
theorem addrOf_eq_fixedOf (m : Mem) (p : Ptr) :
    m.addrOf p = (m.fixedOf p.blk).map (·.addr + p.off) := by
  unfold addrOf fixedOf; cases m.meta? p.blk <;> rfl

/-- The ranges of the alive blocks. Dead and freed blocks occupy nothing: a block allocated after
another died may reuse its addresses (docs: pointers, "Admissible layouts and address reuse"). -/
def occupied (m : Mem) : List Layout.Range := (m.blocks.toList.filter (·.live = .alive)).map (·.range)

/-- **Block `k` is dead and an alive block has taken some of its addresses** (the reuse rule): a
stack end or `lifetime.end` left it dead, and a block alive now occupies part of its range
(`occupied`; dead blocks occupy nothing, so a block made since may take their addresses, docs:
pointers, "Dead blocks whose addresses were reused"). A load through a pointer into it is then
`unsupported` (`reusedRead`); without such a block it reads poison (`bytesOf`). False for an alive
or freed block. -/
def reused (m : Mem) (k : BlockMeta) : Bool :=
  k.live == .dead && m.occupied.any fun r => !decide (Layout.Disjoint k.addr.toNat k.size r)

/-- A block that is not dead is never reused (`reused`). -/
theorem reused_of_live_ne {m : Mem} {k : BlockMeta} (h : k.live ≠ .dead) : m.reused k = false := by
  unfold reused
  cases hk : k.live with
  | dead => exact absurd hk h
  | alive => rfl
  | freed => rfl

/-- The liveness of block `b` (`Liveness`), its reuse included (`reused`); a block that does not
exist reads as freed, as for `liveOf`. -/
def livenessOf (m : Mem) (b : BlockId) : Liveness :=
  ((m.meta? b).map fun k => ⟨k.live, k.hidden, m.reused k, k.noModRef⟩).getD
    ⟨.freed, false, false, false⟩

/-- **No block of the memory is a dead one an alive block has reused** (`reused`): where `check`
and the reader-based `checkIn` agree on a read (`check_eq_checkIn_of`). -/
def NoReuse (m : Mem) : Prop := ∀ b k, m.meta? b = some k → m.reused k = false

/-- What a new block starting in state `l` must avoid: the alive blocks if it starts alive; nothing
if it starts dead, since it is checked when `lifetime.start` makes it alive (`lifetime`). -/
def rivals (m : Mem) (l : Live) : List Layout.Range := if l = .alive then m.occupied else []

/-- The bump pointer: one past the newest block, a zero-size block counting one byte. -/
def floor (m : Mem) : Nat :=
  match m.blocks.back? with
  | some k => k.addr.toNat + max k.size 1
  | none => 1

/-- **The address of a new block** of `size` bytes aligned to `align`, in state `live`, from the
oracle's answer `c`: `Layout.decode` at the memory's layout (`place_eq_decode`, under `Marked`),
with the bump-pointer case decided without the alive ranges. Every block ends at or below the
high-water mark (`hwm`), so an address at or above it overlaps none: an answer that passes the
static part (`Layout.Static`) there is taken, and when the answer fails the static part (the
all-zero oracle's `0`), so is the first candidate, the bump pointer rounded up, if it passes it
there (`Layout.decode_above_mark`, `Layout.decode_first_above_mark`). Otherwise the alive ranges
are read. The bump-pointer case costs a constant number of steps, not one per block. -/
def place (m : Mem) (live : Live) (size align c : Nat) : Option Nat :=
  if Layout.Static layout size align c then
    if m.hwm ≤ c then some c else Layout.decode layout (m.rivals live) m.floor size align c
  else
    let f := Layout.alignUp (Nat.lcm align layout.maxAlign) m.floor
    if Layout.Static layout size align f ∧ m.hwm ≤ f then some f
    else Layout.decode layout (m.rivals live) m.floor size align c

/-- A fresh block (`newBlock`) of `size` bytes in state `live`, at the address the oracle's answer
`c` decodes to (`place`, `Layout.decode`): `oom` when no address is admissible. An alignment of 0 (not a
power of two; every access through such a block is misaligned, `check`) constrains nothing.
Every field of the block's `Fixed` record is given here once and for all: `unnamed` and `label`
(module initialisation, `allocGlobal`, `allocFunc`), the home space `space`, the region `region`
(a group's block in a GPU launch, `allocShared`), the copy mark `copy` (`allocCopy`), and
`startsDead` from `live`. The choice of address reads none of them: the address is in the generic
numbering, where blocks of every space are disjoint (`IR/Target.lean`). -/
def alloc (m : Mem) (size align : Nat) (kind : Kind) (live : Live) (c : Nat)
    (unnamed label : Bool := false) (space : AddrSpace := 0) (region : Region := .all)
    (copy : Bool := false) : Except Outcome (Ptr × Mem) :=
  match m.place live size (max align 1) c with
  | some x =>
    .ok (m.newBlock { size, align, addr := BitVec.ofNat 64 x, kind, space, region, unnamed, label,
                      copy, startsDead := live == .dead, live })
  | none => .error .oom

/-! ## Access checks -/

/-- The UB outcome of a violated memory rule. -/
abbrev ub {α : Type} (why : String) : Except Outcome α := .error (.ub why)

/-- **An access of `n` bytes at alignment `al` through a pointer without provenance at address `a`
that the semantics left unresolved** (`.noprov a`, an `inttoptr` result, docs: pointers, "Accesses
through an address without provenance"). The semantics resolves such a pointer at its use by
exposure before it reaches here (`PPtr.resolveR`, `IR/Sem/Resolve.lean`; ledger row R36; docs:
pointers, "Resolving a pointer made from an integer"): among the blocks that hold the address, one
whose address was exposed before the cast and that also holds the cast's address resolves it, and
one not exposed before the cast (never, or only after it) makes the use UB. What reaches here is the
rest: a holder that does not hold the cast's address; a pointer without a stamp (read back from
memory) whose block is exposed now; a block a live parameter's shadow sits on; a data-flow
contributor into it that carries a root (`StG.exposedRes`); an address no block of the module
holds, which "may be associated with address ranges allocated through mechanisms other than those
provided by LLVM" (`LangRef c46feed:3853-3855`), memory the environment may have mapped
and the model does not hold; a use on a heap whose state
resolves nothing (`StG.blocksAt`: the guessing heap's thread part in a module that spawns); and the
callers that judge such a pointer without resolving it (a synchronisation object's pointer,
`IR/Concurrency/ThreadLib.lean`). The address decides three rules whatever object the pointer is
based on, which stay UB: address 0 (the null pointer of space 0 is associated with no address,
`LangRef c46feed:3849`; through another space `spaceCheck` answers `unsupported` first), an address
the access's alignment does not divide (the alignment rule reads the address, `alignedAt`), and a
range that wraps past the top of the address space (no object does). Otherwise the answer is
`unsupported`. -/
def noprovAccess (a : BitVec 64) (n al : Nat) : Outcome :=
  if a = 0 then .ub "null pointer dereference"
  else if a.toNat % al ≠ 0 then .ub "misaligned access"
  else if 2 ^ 64 < a.toNat + n then .ub "out-of-bounds access"
  else .unsupported "memory access through a pointer without provenance (inttoptr): the object \
    it is based on is not tracked"

/-- A pointer that may be dereferenced by an access of `n` bytes at alignment `al`: a poison
pointer is UB (`LangRef c46feed:5554-5556`); a pointer without provenance is `noprovAccess`. -/
def deref (p : PPtr) (n : Nat := 0) (al : Nat := 1) : Except Outcome Ptr :=
  match p with
  | .val p => .ok p
  | .noprov a .. => .error (noprovAccess a n al)
  | .poison => ub "memory access through a poison pointer"

/-- Read or write. -/
inductive Access where
  | read | write
  deriving DecidableEq, Repr

/-- The block clause of the alignment rule (`alignedAt`): an offset `off` into a block with
metadata `A` is `k`-aligned for every base address the block may have. -/
abbrev _root_.LLVM2Lean.IR.BlockMeta.alignsAt (A : BlockMeta) (off : BitVec 64) (k : Nat) : Prop :=
  0 < A.align ∧ A.align % k = 0 ∧ off.toNat % k = 0

/-- `BlockMeta.alignsAt` on the fixed fields. -/
abbrev _root_.LLVM2Lean.IR.Fixed.alignsAt (A : Fixed) (off : BitVec 64) (k : Nat) : Prop :=
  0 < A.align ∧ A.align % k = 0 ∧ off.toNat % k = 0

theorem _root_.LLVM2Lean.IR.BlockMeta.alignsAt_eq (A : BlockMeta) (off : BitVec 64) (k : Nat) :
    A.alignsAt off k = A.fixed.alignsAt off k := rfl

/-- **The alignment a `llvm.ptrmask` anchor gives `p`** (`Root.mask o g`): offset `o` of `p`'s block
lies at an address `g` divides, whatever base address the block has, so `p`'s address is
`k`-aligned when `k` divides `g` and `p.off - o` (modulo `2^64`). It reads no address. The access
rules accept it where the block's alignment does not align the access (`Fixed.alignsFor`; `check`,
`checkLive`, `checkIn`, `checkZero`), and so do `assume`'s `align` bundle, `llvm.load.relative` and
a volatile access outside the module's memory (`Tests/IR/Sem/Pairs/Memory.lean`, "Alignment after
`llvm.ptrmask`"). -/
def _root_.LLVM2Lean.IR.Ptr.maskAligns (p : Ptr) (k : Nat) : Bool :=
  p.tags.any fun
    | .mask o g => g % k == 0 && (p.off - BitVec.ofNat 64 o).toNat % k == 0
    | _ => false

/-- `Ptr.maskAligns` of a pointer value; `false` but for a pointer with provenance. -/
def _root_.LLVM2Lean.IR.PPtr.maskAligns : PPtr → Nat → Bool
  | .val q, k => q.maskAligns k
  | _, _ => false

/-- A pointer without roots carries no anchor. -/
@[simp] theorem _root_.LLVM2Lean.IR.Ptr.maskAligns_nil (b : BlockId) (off : BitVec 64) (k : Nat) :
    (⟨b, off, []⟩ : Ptr).maskAligns k = false := rfl

/-- **The access clause of the alignment rule**: an access at alignment `k` through `p`, into a
block with fixed fields `A`, is aligned whatever base address the block has, by the block's
alignment (`alignsAt`: `k` divides the block's alignment and `p`'s offset) or by `p`'s
`llvm.ptrmask` anchor (`Ptr.maskAligns`). An access's `align` is "the alignment of the memory
address", and only overestimating it is UB (`LangRef c46feed:12402-12405`, `store`:
`:12542-12545`); the anchor shows the address aligned on every layout, as the block's alignment
does, so the clause still judges every placement of the block (docs: memory access and addressing
operations, "One alignment rule over every layout"). The block must have an alignment either way
(a block of alignment 0 gets no anchor, `Ptr.masked`). Each divisibility fact of `alignsAt` stands
in its place with the anchor as its alternative, so a proof that takes the facts apart keeps its
shape; `alignsFor_iff` states it as the block clause or the anchor. -/
abbrev _root_.LLVM2Lean.IR.Fixed.alignsFor (A : Fixed) (p : Ptr) (k : Nat) : Prop :=
  0 < A.align ∧ (A.align % k = 0 ∨ p.maskAligns k = true) ∧
    (p.off.toNat % k = 0 ∨ p.maskAligns k = true)

/-- `Fixed.alignsFor` on a block's metadata. -/
abbrev _root_.LLVM2Lean.IR.BlockMeta.alignsFor (A : BlockMeta) (p : Ptr) (k : Nat) : Prop :=
  0 < A.align ∧ (A.align % k = 0 ∨ p.maskAligns k = true) ∧
    (p.off.toNat % k = 0 ∨ p.maskAligns k = true)

theorem _root_.LLVM2Lean.IR.BlockMeta.alignsFor_eq (A : BlockMeta) (p : Ptr) (k : Nat) :
    A.alignsFor p k = A.fixed.alignsFor p k := rfl

/-- **The access clause is the block clause or the anchor** (in a block with an alignment). -/
theorem _root_.LLVM2Lean.IR.Fixed.alignsFor_iff {A : Fixed} {p : Ptr} {k : Nat} :
    A.alignsFor p k ↔ A.alignsAt p.off k ∨ (0 < A.align ∧ p.maskAligns k = true) := by
  constructor
  · rintro ⟨h0, h1 | hm, h2 | hm'⟩
    · exact .inl ⟨h0, h1, h2⟩
    · exact .inr ⟨h0, hm'⟩
    · exact .inr ⟨h0, hm⟩
    · exact .inr ⟨h0, hm⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, hm⟩)
    · exact ⟨h0, .inl h1, .inl h2⟩
    · exact ⟨h0, .inr hm, .inr hm⟩

/-- The block clause gives the access clause. -/
theorem _root_.LLVM2Lean.IR.Fixed.alignsFor_of_alignsAt {A : Fixed} {p : Ptr} {k : Nat}
    (h : A.alignsAt p.off k) : A.alignsFor p k :=
  ⟨h.1, .inl h.2.1, .inl h.2.2⟩

/-- Without an anchor that aligns the access, the access clause is the block clause. -/
theorem _root_.LLVM2Lean.IR.Fixed.alignsFor_iff_of_not {A : Fixed} {p : Ptr} {k : Nat}
    (hm : p.maskAligns k = false) : A.alignsFor p k ↔ A.alignsAt p.off k := by
  simp [hm]

/-- **The alignment rule**: `p` is aligned to `k` whatever base address its block has. It is the
one predicate for every alignment the semantics checks or claims:
* `.val q` in a non-null block with metadata `A`: `0 < A.align ∧ k ∣ A.align ∧ k ∣ q.off`
  (Alive2 `Pointer::isAligned`);
* `.val q` in the null block (address 0): `k ∣ q.off`;
* `.noprov a`: `k ∣ a`, the address itself;
* `.poison`, or a block that does not exist: false.

It never reads `Fixed.addr`, so it is layout-independent: a fact proved once holds for every
layout the oracle may choose (docs: memory access and addressing operations, "One alignment rule
over every layout"), which is what safety quantifies over. It is used by
* `check` (loads, stores, memory intrinsics, built-ins), within its access clause
  (`Fixed.alignsFor`), which also accepts a `llvm.ptrmask` anchor: the access is UB when both fail;
* `alignedRun`, the test of the `align` attribute and `!align` metadata (`ValMd.applyLeaf`), which
  tries it first: the value becomes poison when both fail;
* `assume` with an `align` operand bundle, offset included: UB;
* `abiCheck`, for the alignment of `sret` and `byval` arguments.

Since the check accepts whatever the claim does (`Fixed.alignsFor_of_alignsAt`), a caller's
`align k` fact on an argument proved by this rule proves the callee's `align k` loads through it,
whatever the layout; the attribute keeping the value gives only `alignedRun`. `x % k = 0` is
`k ∣ x` (`Nat.dvd_iff_mod_eq_zero`). -/
def alignedAt (m : Mem) (p : PPtr) (k : Nat) : Bool :=
  match p with
  | .val q =>
    if q.blk = 0 then q.off.toNat % k = 0 else
    match m.meta? q.blk with
    | some A => decide (A.alignsAt q.off k)
    | none => false
  | .noprov a .. => a.toNat % k = 0
  | .poison => false

/-- `alignedAt` on a pointer into an existing non-null block is the block's clause, the one
`check` tests. -/
theorem alignedAt_val {m : Mem} {p : Ptr} {k : BlockMeta} (a : Nat) (h0 : p.blk ≠ 0)
    (hk : m.meta? p.blk = some k) : m.alignedAt (.val p) a = decide (k.alignsAt p.off a) := by
  simp [alignedAt, h0, hk]

/-- **The alignment rule from the fixed fields** `k?` of `p`'s block (`fixedP`, as the heap's record
request `fixedOf` answers them): `alignedAt` (`alignedAtF_fixedP`). -/
def alignedAtF (k? : Option Fixed) (p : PPtr) (k : Nat) : Bool :=
  match p with
  | .val q =>
    if q.blk = 0 then q.off.toNat % k = 0 else
    match k? with
    | some A => decide (A.alignsAt q.off k)
    | none => false
  | .noprov a .. => a.toNat % k = 0
  | .poison => false

@[simp] theorem alignedAtF_fixedP (m : Mem) (p : PPtr) (k : Nat) :
    alignedAtF (m.fixedP p) p k = m.alignedAt p k := by
  cases p with
  | val q =>
    simp only [alignedAtF, alignedAt, fixedP, fixedOf]
    cases m.meta? q.blk <;> rfl
  | noprov a => rfl
  | poison => rfl

/-- **A claimed alignment proves the access's**: if `p` satisfies the alignment rule at `a` (an
`align a` attribute or `!align a` keeping the value gives only `alignedRun`), an access through `p`
at alignment `a` passes `check`'s alignment clause (`Fixed.alignsFor_of_alignsAt`), whatever the
layout. -/
theorem alignsAt_of_alignedAt {m : Mem} {p : Ptr} {k : BlockMeta} {a : Nat} (h0 : p.blk ≠ 0)
    (hk : m.meta? p.blk = some k) (h : m.alignedAt (.val p) a = true) : k.alignsAt p.off a := by
  rw [alignedAt_val a h0 hk] at h; exact of_decide_eq_true h

/-- **Alignment on the run's address**, the test of the `align` attribute's and `!align`
metadata's poison (the data layout is the
module's `target datalayout`, and the placement of the blocks, their addresses, is a
nondeterministic choice of the run, each block aligned at least as the layout and its
allocation require, so the poison is decided on the address the run gives `p`; docs: readings of
LangRef, "Alignment decided on the run's address"): its block's base address plus its offset, or the
address of a pointer without provenance, is a multiple of `k`; `false` for poison. A run in which
another placement would misalign `p` is a different run, and its poison is not this one's.
The alignment rule (`alignedAt`, every layout) implies it in a memory whose blocks lie at
addresses their alignment divides (`Mem.Wf`, `aligned_addr`), so it is tested first: what a proof
derives from the rule (a caller's `align` argument, `alignsAt_of_alignedAt`) carries over. The
accesses' UB stays with the rule (`check`): safety quantifies over the layouts. -/
def alignedRun (m : Mem) (p : PPtr) (k : Nat) : Bool :=
  m.alignedAt p k ||
    match p with
    | .val q => ((m.meta? q.blk).map fun A => (A.addr + q.off).toNat % k == 0).getD false
    | .noprov a .. => a.toNat % k == 0
    | .poison => false

/-- `alignedRun` from the fixed fields `k?` of `p`'s block (`fixedP`), as the heap's record request
`fixedOf` answers them (`alignedRunF_fixedP`). -/
def alignedRunF (k? : Option Fixed) (p : PPtr) (k : Nat) : Bool :=
  alignedAtF k? p k ||
    match p with
    | .val q => (k?.map fun A => (A.addr + q.off).toNat % k == 0).getD false
    | .noprov a .. => a.toNat % k == 0
    | .poison => false

@[simp] theorem alignedRunF_fixedP (m : Mem) (p : PPtr) (k : Nat) :
    alignedRunF (m.fixedP p) p k = m.alignedRun p k := by
  cases p with
  | val q =>
    simp only [alignedRunF, alignedRun, alignedAtF_fixedP]
    congr 1
    simp only [fixedP, fixedOf, Option.map_map]
    cases m.meta? q.blk <;> rfl
  | noprov a => rfl
  | poison => rfl

/-- The alignment rule passes the run's test (`alignedRun`). -/
theorem alignedRun_of_alignedAt {m : Mem} {p : PPtr} {k : Nat} (h : m.alignedAt p k = true) :
    m.alignedRun p k = true := by
  simp [alignedRun, h]

/-- **A load from a caller's block hidden by a `tail` call** (docs: calls, "Tail calls"). Both
markers "imply that the callee does not access any value derived from the caller's stack frame,
which is torn down before the callee runs" (`LangRef c46feed:14193-14194`), with no consequence
stated. A store there is UB either way: to a torn-down frame it is a store to a stack object outside
its lifetime (`LangRef c46feed:3830-3832`). A load is `unsupported`: the marker's guarantee would
make it UB, the dead-object exception poison, and the text does not decide; where LLVM exploits the
guarantee (the caller's `alloca` under a call without a `byval` argument, `BlockMeta.noModRef`) the
load is UB instead (`tailAllocaMsg`). The checks test it last, so a load that is UB whatever the
hide decides (freed, out of bounds, misaligned) stays UB. -/
def hiddenRead : Outcome :=
  .unsupported "load from a caller's stack during a tail call: LangRef states no consequence"

/-- **A load from a caller's `alloca` that a `tail` call hides, where LLVM exploits the hide**
(`BlockMeta.noModRef`; docs: calls, "Tail calls"; readings of LangRef, "Tail callees reading the
caller's alloca"): UB, a recorded reading of the markers' guarantee that follows LLVM. LLVM 23.1.6's
alias analysis answers that a call marked `tail` or `musttail` with no `byval` argument neither
reads nor writes an `alloca` of its caller (BasicAA's `NoModRef`, `BasicAliasAnalysis.cpp:938-947`
at `llvmorg-23.1.3`, unchanged at 23.1.6), and DSE deletes the caller's store the callee would read
(`corpus/llvm-readings/c01-tail-hide.ll`, `c40-tail-musttail.ll`, `c44-tail-memcpy.ll`,
`c45-tail-nested.ll`, `c46-tail-dyn-alloca.ll`). Tested where `hiddenRead` is, after the rules the
hide does not decide. -/
def tailAllocaMsg : String :=
  "load from a caller's alloca during a tail call (LLVM reads the call as not accessing it)"

/-- **A load from a dead stack object whose addresses an alive block has taken** (`reused`). A
load from a stack object outside its lifetime "returns a poison value" (`LangRef c46feed:3830-
3831`), and LangRef gives no rule once another object occupies its addresses: the readings differ
(the old object's poison, or the new object's bytes, which a compiled load reads). So the load is
`unsupported`, tested last, after the rules that decide UB (freed, out of bounds, misaligned). A
store there is UB whatever the reading (a stack object outside its lifetime). -/
def reusedRead : Outcome :=
  .unsupported "load from a dead stack object whose addresses an alive block has taken: LangRef \
    states no rule"

/-- **A zero-size access to a block a `tail` call hides** (a `load` or `store` of `{}` or
`[0 x T]`, `storeSize` 0, through a caller's frame during the call): `unsupported`. Such an access
touches no byte, and the markers' guarantee that the callee does not access the caller's `alloca`s
(`LangRef c46feed:14193-14194`; docs: calls, "Tail calls") may or may not cover an access of no
byte. No LLVM 23.1.6 pass acts
on it: InstCombine deletes a simple load or store of such a type, which unpacks into no access
(`unpackLoadToAggregate`, `unpackStoreToAggregate`, `InstCombineLoadStoreAlloca.cpp:725, 1326` at
`llvmorg-23.1.6`), SimplifyCFG keeps it, and a deleted store before the call changes no byte it
reads; and llubi models no `tail` marker (no `isTailCall` or `isMustTail` in `tools/llubi/` at
`llvmorg-23.1.6`), so it gives no answer (`corpus/llvm-readings/c70-zero-size-kinds.ll`, entry
`tail_load`). So the semantics refuses it, by the rule's step 3 (docs: readings of LangRef, "How a
reading is chosen"). The other rules a sized access breaks are UB at size 0 too (`zeroUB`).

**A store of no byte to another read-only block** (not `Fixed.constant`: a function or a label
address, `allocFunc`; a global of a read-only space or outside space 0) answers the same, a sound
step short of llubi's answer. LangRef reads two ways at zero bytes and no pass acts (SimplifyCFG
keeps the store), and llubi runs it as defined where it does not make the block constant, so its
write check passes (`tools/llubi/lib/ExecutorBase.cpp:80-84` at `llvmorg-23.1.6`;
`corpus/llvm-readings/c94-zero-code-store.ll`; a writable global of NVPTX's space 4 likewise).
Defined here, it would be a write `check` lets through to a read-only block, which the access laws exclude
(`check_eq_ok_iff`). -/
def zeroSizeAccess : Outcome :=
  .unsupported "zero-size access to a block a tail call hides, or zero-size store to a function, a \
    label address or a read-only global outside address space 0: LangRef reads two ways at zero \
    bytes; for the first neither an LLVM pass nor llubi gives an answer, for the second llubi's \
    (defined where the IR does not say constant) is not modelled"

/-- **The rules a zero-size access meets that a sized access's would refuse**, from the block's
fixed fields `k` and liveness `l`: a freed block; a store into a block a `tail` call hides, a dead
block or read-only memory; an offset past the end (one past it is in bounds); a block a `tail` call
hides. With the alignment and the reuse rule (`reusedRead`, last), they are `checkLive`'s rules at
size 0, as a disjunction (`checkLive_zero_ok_iff`). A read of a dead block is not one:
it reads poison, no byte (`LangRef c46feed:3830`). Each is UB (`zeroUB`) but the hide and a store to
a code block (read-only, not `Fixed.constant`), which are `unsupported` (`zeroSizeAccess`); the C
library's pointer check makes them all UB (`checkRecC`). -/
def zeroRefused (k : Fixed) (l : Liveness) (p : Ptr) (acc : Access) : Prop :=
  l.live = .freed ∨ (acc = .write ∧ (l.hidden = true ∨ l.live = .dead ∨ k.readOnly = true)) ∨
    k.size < p.off.toNat ∨ l.hidden = true

instance (k : Fixed) (l : Liveness) (p : Ptr) (acc : Access) : Decidable (zeroRefused k l p acc) := by
  unfold zeroRefused; infer_instance

/-- **The rules of a zero-size access that are UB**: an access to a freed block, a store to a dead
block or to a constant global (`Fixed.constant`), an offset past the end (one past it is in bounds).
LangRef reads two
ways at zero bytes ("undefined behavior to access an allocated object that isn't alive",
`LangRef c46feed:3820-3822`; "Storing to it is still undefined behavior", `:3830-3832`; the bounds
and read-only rules likewise), and no LLVM 23.1.6 pass acts on either reading (InstCombine deletes
such an access, SimplifyCFG keeps it: `corpus/llvm-readings/c52-zero-freed.ll`,
`c53-zero-far-past.ll`, `c70-zero-size-kinds.ll`). llubi's reading settles it, the rule's step 3
(docs: readings of LangRef, "How a reading is chosen"): it checks an access of no byte as a sized one
(`ExecutorBase::verifyMemAccess`, `tools/llubi/lib/ExecutorBase.cpp:57-113` at `llvmorg-23.1.6`):
UB through a freed object (`:73-78`), a store to an object that is not alive (`:73-78`) or constant
(`:80-84`), an offset outside `[0, size]` (`:94-113`); a load of a stack object outside its
lifetime reads poison (`:70-72`). `c70-zero-size-kinds.ll`'s entries `freed_*`, `lt_*`, `oob_*`,
`ro_store` run so. A function, a label address or a global the IR leaves writable in a target's
read-only space is not constant in llubi (`Fixed.constant`), so a store of no byte there is not UB
(`zeroSizeAccess`, `c94-zero-code-store.ll`). The block of a
returned frame is dead here (`popFrame`, `endAll`), so a store
there is UB and a load is defined, as at any size: the Attributor gives a returned `alloca`
`dereferenceable` and hoists a load from it (`AttributorAttributes.cpp:5007-5008`,
`IR/Value.cpp:965-970`, `:840-844`; `corpus/llvm-readings/c85-frame-load-speculated.ll`), so the
pass decides. llubi
frees the frame (`Interpreter.cpp:2851-2853`) and reads `c70`'s `frame_load` as UB: a known
disagreement, the pass deciding. -/
def zeroUB (k : Fixed) (l : Liveness) (p : Ptr) (acc : Access) : Prop :=
  l.live = .freed ∨ (acc = .write ∧ l.live = .dead) ∨ (acc = .write ∧ k.constant = true) ∨
    k.size < p.off.toNat

instance (k : Fixed) (l : Liveness) (p : Ptr) (acc : Access) : Decidable (zeroUB k l p acc) := by
  unfold zeroUB; infer_instance

/-- **The answer of a zero-size access `zeroRefused` refuses**: UB, with a sized access's message,
where `zeroUB` holds, in a sized access's order; else `zeroSizeAccess` (a block a `tail` call
hides, or a store to a code block). -/
def zeroRefusal (k : Fixed) (l : Liveness) (p : Ptr) (acc : Access) : Outcome :=
  if l.live = .freed then .ub "use after free"
  else if acc = .write ∧ l.live = .dead then .ub "store to a stack object outside its lifetime"
  else if acc = .write ∧ k.constant = true then .ub "store to read-only memory"
  else if k.size < p.off.toNat then .ub "out-of-bounds access"
  else zeroSizeAccess

/-- **The rules of a zero-size access** after the block's existence (`check`, `checkLive`,
`checkIn`, in one order: null, existence, then these): UB if the alignment overestimates the
pointer's (the access clause of the alignment rule, `Fixed.alignsFor`: the block's alignment or a
`llvm.ptrmask` anchor), `zeroRefusal` where a sized access's rule would refuse it
(`zeroRefused`: UB, `zeroUB`, but for a block a `tail` call hides, `zeroSizeAccess`), then the reuse
rule as for a sized read (`reusedRead`, so that the reader's
form `checkIn` leaves it to `check`, as at any size), else none. -/
def checkZero (k : Fixed) (l : Liveness) (p : Ptr) (a : Nat) (acc : Access) : Except Outcome Unit :=
  if ¬ k.alignsFor p a then ub "misaligned access"
  else if zeroRefused k l p acc then .error (zeroRefusal k l p acc)
  else if acc = .read ∧ l.reused then .error reusedRead
  else .ok ()

/-- The metadata of the block an access of `n` bytes at alignment `a` through `p` touches, or the
UB it raises, `unsupported` for a load from a block a `tail` call hides (`hiddenRead`; UB where LLVM
reads the hiding call as not accessing the block, `BlockMeta.noModRef`, `tailAllocaMsg`) or from a
dead block an alive one has reused (`reusedRead`) (the access rules of the module docstring; the
alignment clause is `BlockMeta.alignsFor`: the block's alignment, `alignedAt`'s clause
`BlockMeta.alignsAt`, or a `llvm.ptrmask` anchor). An access of no byte meets `checkZero` instead
of the rules after the block's existence (`zeroRefusal`). -/
def check (m : Mem) (p : Ptr) (n a : Nat) (acc : Access) : Except Outcome BlockMeta :=
  if p.blk = 0 then ub "null pointer dereference" else
  match m.meta? p.blk with
  | none => ub "access to a block that does not exist"
  | some k =>
    if n = 0 then
      (checkZero k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ p a acc).map fun _ => k
    else if k.live = .freed then ub "use after free"
    else if acc = .write ∧ k.hidden then ub "store to a caller's stack during a tail call"
    else if acc = .write ∧ k.live = .dead then ub "store to a stack object outside its lifetime"
    else if acc = .write ∧ k.readOnly then ub "store to read-only memory"
    else if k.size < p.off.toNat + n then ub "out-of-bounds access"
    else if ¬ k.alignsFor p a then ub "misaligned access"
    else if k.hidden ∧ k.noModRef then ub tailAllocaMsg
    else if k.hidden then .error hiddenRead
    else if acc = .read ∧ m.reused k then .error reusedRead
    else .ok k

/-- **`check`'s rules after the block's existence**, from its fixed fields `k` and its liveness `l`
(what the heap's record requests `fixedOf` and `liveOf` answer; `checkR`, `IR/Sem/HeapClass.lean`),
in `check`'s order (`checkZero` for an access of no byte). -/
def checkLive (k : Fixed) (l : Liveness) (p : Ptr) (n a : Nat) (acc : Access) :
    Except Outcome Unit :=
  if n = 0 then checkZero k l p a acc
  else if l.live = .freed then ub "use after free"
  else if acc = .write ∧ l.hidden then ub "store to a caller's stack during a tail call"
  else if acc = .write ∧ l.live = .dead then ub "store to a stack object outside its lifetime"
  else if acc = .write ∧ k.readOnly then ub "store to read-only memory"
  else if k.size < p.off.toNat + n then ub "out-of-bounds access"
  else if ¬ k.alignsFor p a then ub "misaligned access"
  else if l.hidden ∧ l.noModRef then ub tailAllocaMsg
  else if l.hidden then .error hiddenRead
  else if acc = .read ∧ l.reused then .error reusedRead
  else .ok ()

/-- **`check` from the record requests' answers**: UB on the null block, UB if the block does not
exist, then `checkLive` on its fixed fields and liveness; the fixed fields and the liveness on
success (`check_map_eq`). -/
def checkRec (k? : Option Fixed) (l : Liveness) (p : Ptr) (n a : Nat) (acc : Access) :
    Except Outcome (Fixed × Liveness) :=
  if p.blk = 0 then ub "null pointer dereference" else
  match k? with
  | none => ub "access to a block that does not exist"
  | some k => (checkLive k l p n a acc).map fun _ => (k, l)

/-- **The record check of a C library pointer argument** (`Libc.cArea`): `checkRec`, but UB at
length 0 where a sized access's rule would refuse the pointer (`zeroRefused`), where the memory
answers `zeroSizeAccess` (a block a `tail` call hides): C17 makes a pointer that is not valid UB
for the library functions whatever the length (7.24.1p2 with 7.1.4), which settles what LangRef
leaves open at zero bytes. Pure, so that
the library's step meets no new branch (`checkRecC_of_ne_zero`, `checkRecC_eq_ok`). -/
def checkRecC (k? : Option Fixed) (l : Liveness) (p : Ptr) (n a : Nat) (acc : Access) :
    Except Outcome (Fixed × Liveness) :=
  if n = 0 ∧ p.blk ≠ 0 ∧ k?.any (fun k => decide (zeroRefused k l p acc)) = true then
    ub "library call: a pointer that is not valid, with a length of 0 (C17 7.24.1p2 with 7.1.4)"
  else checkRec k? l p n a acc

/-- `check` is `checkRec` on the block's fixed fields and liveness (`fixedOf`, `livenessOf`). -/
theorem check_map_eq (m : Mem) (p : Ptr) (n a : Nat) (acc : Access) :
    (m.check p n a acc).map
        (fun k => (k.fixed, (⟨k.live, k.hidden, m.reused k, k.noModRef⟩ : Liveness))) =
      checkRec (m.fixedOf p.blk) (m.livenessOf p.blk) p n a acc := by
  unfold check checkRec fixedOf livenessOf
  by_cases h0 : p.blk = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    cases m.meta? p.blk with
    | none => rfl
    | some k =>
      simp only [Option.map, Option.getD, checkLive, checkZero, BlockMeta.readOnly_eq, BlockMeta.alignsFor_eq]
      repeat' split
      all_goals first | rfl | (exfalso; contradiction) | simp_all

/-- The bytes an access reads: poison if the block is dead (`LangRef c46feed:3830-3832`). -/
def bytesOf (m : Mem) (k : BlockMeta) (p : Ptr) (n : Nat) : List Byte :=
  if k.live = .dead then Byte.poisons n else m.readBytes p.blk p.off.toNat n

/-! ## Load and store -/

/-- Block `b` is an `unnamed_addr` constant or function (`Fixed.unnamed`). -/
def unnamedAt (m : Mem) (b : BlockId) : Bool := ((m.meta? b).map (·.unnamed)).getD false

/-- Block `b` is a label address, reachable or not (`Fixed.label`). -/
def labelAt (m : Mem) (b : BlockId) : Bool := ((m.meta? b).map (·.label)).getD false

/-- Block `b` is hidden by a `tail` call (`BlockMeta.hidden`). -/
def hiddenAt (m : Mem) (b : BlockId) : Bool := ((m.meta? b).map (·.hidden)).getD false

/-- Block `b`'s hide is one LLVM reads as the call not accessing it (`BlockMeta.noModRef`). -/
def noModRefAt (m : Mem) (b : BlockId) : Bool := ((m.meta? b).map (·.noModRef)).getD false

/-- Block `b` is a `byval` copy (`Fixed.copy`): what `freeCopy`'s guard reads. -/
def copyAt (m : Mem) (b : BlockId) : Bool := ((m.meta? b).map (·.copy)).getD false

/-- `unnamedAt` from the fixed fields of the block (`fixedOf`): `false` for none. -/
def _root_.LLVM2Lean.IR.Fixed.unnamedOf (k : Option Fixed) : Bool := (k.map (·.unnamed)).getD false

/-- `labelAt` from the fixed fields of the block (`fixedOf`): `false` for none. -/
def _root_.LLVM2Lean.IR.Fixed.labelOf (k : Option Fixed) : Bool := (k.map (·.label)).getD false

@[simp] theorem unnamedOf_fixedOf (m : Mem) (b : BlockId) :
    Fixed.unnamedOf (m.fixedOf b) = m.unnamedAt b := by
  unfold Fixed.unnamedOf fixedOf unnamedAt; cases m.meta? b <;> rfl

@[simp] theorem labelOf_fixedOf (m : Mem) (b : BlockId) :
    Fixed.labelOf (m.fixedOf b) = m.labelAt b := by
  unfold Fixed.labelOf fixedOf labelAt; cases m.meta? b <;> rfl

/-- The size of block `b` from its fixed fields (`fixedOf`), as `meta?` gives it. -/
@[simp] theorem fixedOf_map_size (m : Mem) (b : BlockId) :
    (m.fixedOf b).map (·.size) = (m.meta? b).map (·.size) := by
  unfold fixedOf; cases m.meta? b <;> rfl

/-- The address of a pointer from its block's fixed fields (`fixedOf`), as `addrOf` gives it. -/
@[simp] theorem fixedOf_map_addr (m : Mem) (p : Ptr) :
    (m.fixedOf p.blk).map (·.addr + p.off) = m.addrOf p := (addrOf_eq_fixedOf m p).symm

/-- A byte as an integer load sees it: the fragment `i` of a pointer `p` stored at space 0 is byte
`i` (little endian) of `p`'s address (`bitcast`'s rule for a byte-type value, applied to loads by
analogy, `IR/Memory/Encode.lean`: pointer bytes read at an integer type give the address bits,
without exposure, `LangRef c46feed:13692-13698`; each block's address is fixed when it is allocated;
docs: memory, "Pointer bytes read as an integer"; pointers, "Block addresses as internal choices"),
poison if `p`'s block does not exist or is `unnamed_addr` (its address is not a function of the
program: poison is below every choice), if it is a label address (`labelAt`: LangRef lets a label's
bits be passed around but not inspected, so they are no function of the program either), or if `p`
carries an `inrange` window (LangRef: `ptrtoint`-like operations "involving memory" on such a
pointer are undefined). Data bytes are unchanged. A label's bytes are poison here rather than
`unsupported`: `Mem.load` must stay monotone in its bytes (`Refine/Mem.lean` `load`), and a fully
poison source byte may be a label's fragment in the target; the load the semantics runs then answers
`unsupported` (`Mem.loadU`, `addrRead`), as `ptrtoint` of a label does. A fragment of a pointer
stored at a space other than 0 is poison too: its bits are an address in that space's numbering,
which the layout does not model (addresses are observed through space 0 only, `IR/Target.lean`). The
block records are read through `fx`, a reader of the fixed fields shaped like the record request
`fixedOf`: a heap that decodes them from the block id resolves bytes with no `Mem` (`resolveByte` is
this reader at a `Mem`). -/
def _root_.LLVM2Lean.IR.Fixed.resolveByte (fx : BlockId → Option Fixed) : Byte → Byte
  | .frag p i as =>
    if as != 0 || Fixed.unnamedOf (fx p.blk) || Fixed.labelOf (fx p.blk) || !p.inrFree then
      Byte.poison
    else
    match (fx p.blk).map (·.addr + p.off) with
    | some a => Byte.ofBits (a.extractLsb' (8 * i.val) 8)
    | none => Byte.poison
  | b => b

/-- **A byte as an integer load of `m` sees it** (`Fixed.resolveByte` through `m`'s fixed fields,
`fixedOf`). -/
def resolveByte (m : Mem) : Byte → Byte := Fixed.resolveByte m.fixedOf

/-- `resolveByte` of a pointer fragment, through the memory's records (`unnamedAt`, `labelAt`,
`addrOf`). -/
theorem resolveByte_frag (m : Mem) (p : Ptr) (i : Fin 8) (as : AddrSpace) :
    m.resolveByte (.frag p i as) =
      if as != 0 || m.unnamedAt p.blk || m.labelAt p.blk || !p.inrFree then Byte.poison else
      match m.addrOf p with
      | some a => Byte.ofBits (a.extractLsb' (8 * i.val) 8)
      | none => Byte.poison := by
  simp only [resolveByte, Fixed.resolveByte, unnamedOf_fixedOf, labelOf_fixedOf, fixedOf_map_addr]

/-- **One pointer's eight fragments in order, stored at space `as`**: the bytes `PPtr.decode` reads
back as that pointer, with its provenance. -/
def _root_.LLVM2Lean.IR.Bytes.ptrInOrder (as : AddrSpace) (bs : List Byte) : Bool :=
  match bs with
  | .frag p _ _ :: _ => decide (bs = p.frags as)
  | _ => false

/-- **A fragment of a pointer based on a parameter** (a `Root.arg` root): a live `captures` may keep
that pointer's address private. -/
def _root_.LLVM2Lean.IR.Byte.argFrag : Byte → Bool
  | .frag p _ _ => p.tags.any fun
    | .arg .. => true
    | _ => false
  | .bits .. | .unspec => false

/-- **The bytes a load of type `t` decodes**, with `r` the map of a pointer fragment to the byte an
integer read sees (`Fixed.resolveByte`; `bitcast`'s rules for a byte-type value, applied to loads
by analogy, `IR/Memory/Encode.lean`):
* an integer or floating-point type: every fragment gives its address byte;
* a vector, an array or a structure: the same at the bytes of its integer and floating-point leaves
  (`Ty.intMask`, `resolveMask`), its pointer and byte-type leaves and its padding as stored;
* `ptr`: one pointer's eight fragments in order at its space as stored, so the pointer keeps its
  provenance (`Bytes.ptrInOrder`); otherwise every fragment gives its address byte, so the bytes
  decode to a pointer without provenance at the address they give, as `bitcast` from a byte type
  does (`LangRef c46feed:13681-13690`). A fragment of a pointer based on a parameter
  (`Byte.argFrag`) reads as poison instead: a live `captures` may keep its address private, and a
  pointer load does not carry the clauses (`Ty.readsAddrBits`);
* `bN`: the bytes as stored.

A fragment whose address bits the model does not give (`Fixed.resolveByte`'s poison cases, and a
parameter's at a pointer) reads as poison, and so does a pointer leaf of an aggregate or a vector
read from fragments that are not one pointer's in order; LangRef gives each a value
(`LangRef c46feed:13689-13698`). `Fixed.loadHidesAddr` finds those loads, for which the load the
semantics runs answers `unsupported` (`Mem.loadU`, `Fixed.loadRefusal`); `Mem.load` reads them as
poison. -/
def _root_.LLVM2Lean.IR.loadBytesBy (r : Byte → Byte) (t : Ty) (bs : List Byte) : List Byte :=
  match t with
  | .int _ | .fp _ => bs.map r
  | .vec n e => resolveMask r (Ty.vec n e).intMask bs
  | .arr n e => resolveMask r (Ty.arr n e).intMask bs
  | .struct p fs => resolveMask r (Ty.struct p fs).intMask bs
  | .ptr as =>
    if Bytes.ptrInOrder as bs then bs
    else bs.map fun b => if b.argFrag then Byte.poison else r b
  | .byte _ | .void => bs

/-- **The bytes a load of type `t` from `m` decodes** (`loadBytesBy` with `m`'s `resolveByte`). -/
def loadBytes (m : Mem) (t : Ty) (bs : List Byte) : List Byte := loadBytesBy m.resolveByte t bs

/-- **A leaf of a load reads address bits the model does not give**: `lb` the bytes of one leaf of
type `lt` (`Ty.leaves`). Where LangRef decides the leaf's value is poison whatever those bits are,
nothing is hidden: a poison bit among the leaf's data bytes ("If at least one bit of `value` is
`poison`, the result is `poison`", `LangRef c46feed:13683-13684,13694-13695`), or, for an integer
whose width is not whole bytes, a nonzero excess bit in its top byte (`:12475-12479`). Otherwise:
* an integer or floating-point leaf holding a fragment whose address the model does not give (`Fixed.resolveByte`'s poison cases: an `unnamed_addr`
  constant or function, `:833-834`, a label address, `:5620-5625`, a pointer with an `inrange`
  window, a block that does not exist, a pointer stored at a space other than 0);
* a pointer leaf of an aggregate or a vector holding a fragment but not one pointer's eight
  fragments in order at its space: mixed, misordered or foreign fragments, or fragments beside data
  bytes, whose address LangRef gives (`:13689-13690`, stated for a byte-type value and read for
  loads by analogy) and the semantics does not decode there (a scalar pointer load decodes it,
  `Fixed.ptrHidesAddr`);
* a vector of sub-byte lanes (one leaf, `Ty.leaves`) holding such a fragment, whatever its other
  bytes: a poison bit makes only its own lane poison (`decode`), so a lane of the fragment's byte
  still reads address bits. -/
def _root_.LLVM2Lean.IR.Fixed.leafHidesAddr (fx : BlockId → Option Fixed) (lt : Ty) (lb : List Byte) :
    Bool :=
  let poisonBit (b : Byte) : Bool :=
    match b with
    | .bits _ pm => pm != 0
    | .frag .. | .unspec => false
  let lost (b : Byte) : Bool :=
    match b with
    | .frag .. => Fixed.resolveByte fx b == Byte.poison
    | .bits .. | .unspec => false
  let isFrag (b : Byte) : Bool :=
    match b with
    | .frag .. => true
    | .bits .. | .unspec => false
  let excess (w : Nat) : Bool :=
    w % 8 != 0 &&
      match lb.getLast?.map (Fixed.resolveByte fx) with
      | some (.bits v pm) => pm == 0 && v.toNat >>> (w % 8) != 0
      | _ => false
  match lt with
  | .vec _ (.int _) | .vec _ (.fp _) => lb.any lost
  | _ =>
  if lb.any poisonBit then false else
  match lt with
  | .int w => lb.any lost && !excess w
  | .fp _ => lb.any lost
  | .ptr as =>
    match lb with
    | .frag p _ _ :: _ => !decide (lb = p.frags as)
    | _ => lb.any isFrag
  | _ => false

/-- **A pointer load reads address bits the model does not give**: `bs` are not one pointer's
fragments in order at space `as` (`Bytes.ptrInOrder`), no bit of them is poison (which makes the
pointer poison whatever its fragments, `LangRef c46feed:13694-13695`), and a fragment among them
reads as poison in `loadBytesBy`: its address is not one the model gives (`Fixed.resolveByte`'s
poison cases) or its pointer is based on a parameter (`Byte.argFrag`). Otherwise the load decodes
the address the bytes give, as `bitcast` from a byte type does (`:13689-13690`). -/
def _root_.LLVM2Lean.IR.Fixed.ptrHidesAddr (fx : BlockId → Option Fixed) (as : AddrSpace)
    (bs : List Byte) : Bool :=
  let poisonBit (b : Byte) : Bool :=
    match b with
    | .bits _ pm => pm != 0
    | .frag .. | .unspec => false
  let lost (b : Byte) : Bool :=
    match b with
    | .frag .. => b.argFrag || Fixed.resolveByte fx b == Byte.poison
    | .bits .. | .unspec => false
  !Bytes.ptrInOrder as bs && !bs.any poisonBit && bs.any lost

/-- **A load reads address bits the model does not give**, where `loadBytesBy` gives poison and
LangRef a value, so the load must be `unsupported`: a pointer load by `Fixed.ptrHidesAddr`, any
other load where some leaf of `t` (`Ty.leaves`) does (`Fixed.leafHidesAddr`). The loads make this
test once they have read the bytes, after the checks whose UB the standard decides
(`Fixed.loadRefusal`, `Mem.loadU`). `fx` reads the fixed fields (`Mem.fixedOf`). -/
def _root_.LLVM2Lean.IR.Fixed.loadHidesAddr (fx : BlockId → Option Fixed) (t : Ty) (bs : List Byte) :
    Bool :=
  match t with
  | .ptr as => Fixed.ptrHidesAddr fx as bs
  | _ =>
    (Ty.leaves t 0).any fun (o, lt) => Fixed.leafHidesAddr fx lt ((bs.drop o).take lt.storeSize)

/-- The byte is unspecified (`Byte.unspec`). -/
def _root_.LLVM2Lean.IR.Byte.isUnspec : Byte → Bool
  | .unspec => true
  | .bits .. | .frag .. => false

/-- **A leaf of a load reads an unspecified byte its value depends on**: `lb` the bytes of one leaf
of type `lt` (`Ty.leaves`). An unspecified byte (`Byte.unspec`) has bits the semantics does not
choose, so the leaf's value is no value the semantics gives, unless LangRef makes it poison whatever
those bits are: a poison bit among an integer's, a floating-point value's or a pointer's bytes ("If
at least one bit of `value` is `poison`, the result is `poison`", `LangRef c46feed:13683-13684,
13694-13695`, read for loads by analogy as `decode` does), or a nonzero excess bit in the defined top
byte of an integer whose width is not whole bytes (`:12475-12479`). A byte-type leaf keeps each
bit's kind and a vector of sub-byte lanes poisons a lane alone, so neither has such an exception. -/
def _root_.LLVM2Lean.IR.Bytes.leafUnspec (lt : Ty) (lb : List Byte) : Bool :=
  let poisonBit (b : Byte) : Bool :=
    match b with
    | .bits _ pm => pm != 0
    | .frag .. | .unspec => false
  let excess (w : Nat) : Bool :=
    w % 8 != 0 &&
      match lb.getLast? with
      | some (.bits v pm) => pm == 0 && v.toNat >>> (w % 8) != 0
      | _ => false
  lb.any Byte.isUnspec &&
    match lt with
    | .int w => !lb.any poisonBit && !excess w
    | .fp _ | .ptr _ => !lb.any poisonBit
    | _ => true

/-- **A load of `t` from the bytes `bs` reads an unspecified byte its value depends on**: some leaf
of `t` (`Ty.leaves`) does (`Bytes.leafUnspec`). Padding is no leaf, so an unspecified padding byte
is read as it is, unseen. The one test of the mark (`Byte.unspec`) a read makes: the loads'
(`Mem.loadU`), a read-modify-write's (`Mem.rmw`) and a C string's (`Mem.readCStr`, at `i8`). -/
def _root_.LLVM2Lean.IR.Bytes.unspecHit (t : Ty) (bs : List Byte) : Bool :=
  (Ty.leaves t 0).any fun (o, lt) => Bytes.leafUnspec lt ((bs.drop o).take lt.storeSize)

/-- A load read an unspecified byte its value depends on (`Bytes.unspecHit`). -/
def unspecRead : Outcome :=
  .unsupported "load of an unspecified byte (the tag llvm.va_end destroyed, C17 7.16.1.3p2): its \
    value is none the semantics chooses"

/-- A load read address bits the model does not give (`Fixed.loadHidesAddr`). -/
def addrRead : Outcome :=
  .unsupported "load of address bits the semantics does not give (an unnamed_addr object's, a \
    label's, an inrange pointer's, another address space's, a parameter's at a pointer, or mixed \
    pointer fragments at a pointer leaf of an aggregate or a vector)"

/-- **The refusal of a load of `t` that read the bytes `bs`**, after the checks whose UB the standard
decides: an unspecified byte its value depends on (`Bytes.unspecHit`, `unspecRead`), then address
bits the model does not give (`Fixed.loadHidesAddr`, `addrRead`); `none` when the load's value is
the one `decode` gives. `fx` reads the fixed fields (`Mem.fixedOf`). -/
def _root_.LLVM2Lean.IR.Fixed.loadRefusal (fx : BlockId → Option Fixed) (t : Ty) (bs : List Byte) :
    Option Outcome :=
  if Bytes.unspecHit t bs then some unspecRead
  else if Fixed.loadHidesAddr fx t bs then some addrRead
  else none

/-- `load t, p, align a` (`LangRef c46feed:12465-12484`). `a` is the instruction's alignment, the ABI
alignment of `t` when omitted. An atomic load reaches it as a plain one, its ordering only a label
(`IR/Concurrency/Label.lean`); so does a volatile load (`IR.Inst.exec`, `IR.volatileOk`). -/
def load (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome Val := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "load of a type without a memory layout")
  let k ← m.check q t.storeSize a .read
  return decode t (m.loadBytes t (m.bytesOf k q t.storeSize))

/-- **The load the semantics runs** (`memAccess`, `Op.load`): `load`, with its refusal
(`Fixed.loadRefusal`: an unspecified byte or address bits the model does not give at a leaf) after
the checks whose UB the standard decides. `load`'s laws hold of it where it succeeds
(`Mem.load_of_loadU`); `load` itself reads such a leaf as poison, but for a byte-type leaf, which
keeps an unspecified byte as it is. -/
def loadU (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome Val := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "load of a type without a memory layout")
  let k ← m.check q t.storeSize a .read
  let bs := m.bytesOf k q t.storeSize
  if let some e := Fixed.loadRefusal m.fixedOf t bs then throw e
  return decode t (m.loadBytes t bs)

/-- **`q` is based on a parameter whose address an activation keeps private, or may**. `bar`
(`StG.addrBarSet`) lists barred pairs, then the marker `(0, 0)` and, after it, the activations
counted live, each as `(a, 0)` (no activation has id `0`, so the marker is no other pair). One of
`q`'s roots names a barred (activation, parameter) pair, a pair whose `captures` allows less than
the whole address while the activation runs (`StG.addrCaptureBarredAt`); or an activation a
barred pair `(0, m)` stands for: one whose id is not an odd multiple of `m`, another thread's over a
heap that does not know its clauses (`HeapReg.unseenBar`); or, past the marker, an activation not
counted live whose parameter did not let its provenance go (`Keep` other than `all`): a copy of
the pointer outlived the call, whose clause is no longer known (`StG.addrEnded`). -/
def _root_.LLVM2Lean.IR.Ptr.barredBy (bar : List (Nat × Nat)) (q : Ptr) : Bool :=
  let bars := bar.takeWhile (· != (0, 0))
  let live := bar.dropWhile (· != (0, 0))
  q.tags.any fun
    | .arg a i k => bars.contains (a, i) ||
        (a != 0 && bars.any fun (z, m) => z == 0 && a % (2 * m) != m) ||
        (k != .all && !live.isEmpty && !live.contains (a, 0))
    | _ => false

/-- **A leaf of a load reads the address of a pointer `bar` keeps private**: `lb` the bytes of one
leaf of type `lt` (`Ty.leaves`). An integer or floating-point leaf reads the address bits of the
pointer fragments it holds (`loadBytesBy`, `Fixed.resolveByte`; "the result is the value encoded
by the input bits", `LangRef c46feed:13697-13698`, for a load by `:12485-12486`), unless a poison
bit makes it poison whatever they are (`:13694-13695`); a vector lane does so whatever its other
lanes (`Fixed.leafHidesAddr`'s rule). A pointer leaf keeps the pointer (`decode`), or reads the
address of fragments that are not one pointer's in order only for pointers based on no parameter
(`loadBytesBy`, `Byte.argFrag`), which no `captures` restricts; a byte leaf keeps its bytes. -/
def _root_.LLVM2Lean.IR.Fixed.leafAddrBarred (bar : List (Nat × Nat)) (lt : Ty) (lb : List Byte) :
    Bool :=
  let barred (b : Byte) : Bool :=
    match b with
    | .frag p _ _ => p.barredBy bar
    | .bits .. | .unspec => false
  let poisonBit (b : Byte) : Bool :=
    match b with
    | .bits _ pm => pm != 0
    | .frag .. | .unspec => false
  match lt with
  | .vec _ (.int _) | .vec _ (.fp _) => lb.any barred
  | .int _ | .fp _ => !lb.any poisonBit && lb.any barred
  | _ => false

/-- **A load of `t` that read the bytes `bs` reads an address a live `captures` keeps private**
(`Fixed.leafAddrBarred` at some leaf, `Ty.leaves`): as a `ptrtoaddr` of the pointer would, which
is refused while the activation runs (`StG.addrCaptureBarred`, `addrBarredRead`; docs: pointers,
"Address capture on definitions"). `bar` empty: never. -/
def _root_.LLVM2Lean.IR.Fixed.loadAddrBarred (bar : List (Nat × Nat)) (t : Ty) (bs : List Byte) :
    Bool :=
  !bar.isEmpty && (Ty.leaves t 0).any fun (o, lt) =>
    Fixed.leafAddrBarred bar lt ((bs.drop o).take lt.storeSize)

@[simp] theorem _root_.LLVM2Lean.IR.Fixed.loadAddrBarred_nil (t : Ty) (bs : List Byte) :
    Fixed.loadAddrBarred [] t bs = false := rfl

/-- **A load of `t` may read address bits a `captures` keeps private**: some leaf is an integer, a
floating-point value or a vector of them (`Fixed.leafAddrBarred`'s leaves). A pointer, a byte type
or an aggregate of them reads none: a pointer load reads only the addresses of pointers based on
no parameter (`loadBytesBy`, `Byte.argFrag`). Its load needs no `bar` (`Inst.exec`). -/
def _root_.LLVM2Lean.IR.Ty.readsAddrBits (t : Ty) : Bool :=
  (Ty.leaves t 0).any fun (_, lt) =>
    match lt with
    | .int _ | .fp _ | .vec _ (.int _) | .vec _ (.fp _) => true
    | _ => false

/-- An integer leaf reads address bits. -/
@[simp] theorem _root_.LLVM2Lean.IR.Ty.readsAddrBits_int (w : Nat) :
    (Ty.int w).readsAddrBits = true := rfl

/-- **The outcome of a step that reads more of an address than a live `captures` allows**: the
memory's side of the one switch `capBreach` (`IR/Sem/Operand.lean`, which `capBreach_eq` ties to
this), for the reads the memory judges since it alone sees the bytes. LLVM 23.1.6's passes act on a
broken address restriction (`corpus/llvm-readings/c62`-`c64`), but a run cannot tell whether the
function's behaviour depends on the address read, so `unsupported` (docs: readings of LangRef, "How
a reading is chosen"); `_exact` as for `capBreach`. -/
abbrev _root_.LLVM2Lean.IR.capBreachOut (_exact : Bool) (why : String) : Outcome :=
  .unsupported why

/-- The refusal of a load that reads an address a live `captures` keeps private, or may (another
thread's call whose clause the heap does not know, `HeapReg.unseenBar`): a run cannot tell whether
the function's behaviour depends on the address (`capBreach`). -/
def addrBarredRead : Outcome :=
  capBreachOut true "the address of a pointer based on a parameter whose captures forbids capturing \
    it (or that may be, where the check cannot tell), made an integer while the call runs (a run \
    cannot tell whether the function's behaviour depends on it): an integer load of the pointer's \
    bytes"

/-- **The load the semantics runs, with the address capture `bar` forbids**: `loadU`, then
refused (`addrBarredRead`) when an integer or floating-point leaf reads the address of a pointer `bar` keeps
private (`Fixed.loadAddrBarred`), after the checks whose UB the standard decides and the load's own
refusal. With `bar = []` it is `loadU` (`loadUB_nil`). -/
def loadUB (m : Mem) (bar : List (Nat × Nat)) (t : Ty) (p : PPtr) (a : Nat) :
    Except Outcome Val := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "load of a type without a memory layout")
  let k ← m.check q t.storeSize a .read
  let bs := m.bytesOf k q t.storeSize
  if let some e := Fixed.loadRefusal m.fixedOf t bs then throw e
  if Fixed.loadAddrBarred bar t bs then throw addrBarredRead
  return decode t (m.loadBytes t bs)

@[simp] theorem loadUB_nil (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadUB [] t p a = m.loadU t p a := by
  simp only [loadUB, loadU, Fixed.loadAddrBarred_nil, Bool.false_eq_true, ↓reduceIte]

/-- **`loadUB` is `loadU` when the bytes read hold no address `bar` keeps private**
(`Fixed.loadAddrBarred` false on the bytes the load reads, whatever block check passed): the law the
integer-load obligation of the specs reduces to (`IntReadOK`). -/
theorem loadUB_of_unbarred {m : Mem} {bar : List (Nat × Nat)} {t : Ty} {p : PPtr} {a : Nat}
    (h : ∀ q k, deref p t.storeSize a = .ok q → m.check q t.storeSize a .read = .ok k →
      Fixed.loadAddrBarred bar t (m.bytesOf k q t.storeSize) = false) :
    m.loadUB bar t p a = m.loadU t p a := by
  unfold loadUB loadU
  cases hd : deref p t.storeSize a with
  | error e => rfl
  | ok q =>
    cases hc : m.check q t.storeSize a .read with
    | error e => simp only [bind, Except.bind, hc]
    | ok k =>
      have hk := h q k hd hc
      simp only [bind, Except.bind, hc, hk, Bool.false_eq_true, ↓reduceIte]

/-- `store t v, p, align a` (`LangRef c46feed:12565-12580`): writes `encode t v` (zero-extended
integers, poison bytes for poison values and padding). -/
def store (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) : Except Outcome Mem := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "store of a type without a memory layout")
  unless t.admits v do throw (.illFormed "store of a value of the wrong type")
  let _ ← m.check q t.storeSize a .write
  return m.writeBytes q.blk q.off.toNat (encode t v)

/-! ## Accesses through an address space

(`IR/Target.lean`; docs: modules and global values, "addrspacecast and accesses through a space") -/

/-- **The address-space check** of an access through a pointer of static space `sp.via`, with the
`!noalias.addrspace` ranges `sp.noalias`: UB if the block's home is not reached through `sp.via`
(`AddrSpace.reaches`: through space 0 every block, through another space only its own blocks; a
cast already gives poison for an unreachable block, so this is the case of a pointer obtained
otherwise, which LangRef leaves undefined: "Memory access through a non-dereferenceable pointer is
undefined behavior in any address space", `LangRef c46feed:4874-4875`), or if the home lies in one of
the ranges (`LangRef c46feed:9285-9289`).

The null block through a space other than 0 is `unsupported`: LangRef assumes the null pointer
non-dereferenceable in space 0 only (`LangRef c46feed:4876-4878`), and a target may place an object
at address 0 of another space (NVPTX's shared memory; `opt` keeps such an access where it makes
the space-0 one `unreachable`), which the null block cannot be; so is the address 0 without
provenance there. Through space 0 the null block, a block that does not exist, poison and
provenance-less pointers pass: `check` and `deref` decide them (UB, or `noprovAccess`). An access
through space 0 without the metadata (`sp = {}`, every access on x86-64) checks nothing. -/
def spaceCheck (m : Mem) (sp : AccSpace) (p : PPtr) : Except Outcome Unit :=
  match p with
  | .val q =>
    if q.blk = 0 then
      if sp.via = 0 then .ok ()
      else .error (.unsupported s!"access through the null pointer of address space {sp.via}, \
        where an object may sit at address 0")
    else match m.meta? q.blk with
    | some k =>
      if !AddrSpace.reaches sp.via k.space then
        ub "access through an address space that does not reach the object's"
      else if sp.excludes k.space then
        ub "!noalias.addrspace: the object is allocated in an excluded address space"
      else .ok ()
    | none => .ok ()
  | .noprov a .. =>
    if a = 0 ∧ sp.via ≠ 0 then .error (.unsupported s!"access through the address 0 of address \
      space {sp.via}, where an object may sit")
    else .ok ()
  | .poison => .ok ()

/-- `load` through a pointer of static space `sp.via` (`Inst.load`): the address-space check, then
the core `load`. Through space 0 without metadata it is the core `load` itself
(`loadVia_generic`), which is what keeps every proof about loads (x86-64 has no other access). -/
def loadVia (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome Val :=
  match sp with
  | ⟨0, []⟩ => m.load t p a
  | sp => do m.spaceCheck sp p; m.load t p a

/-- `loadVia` with the load's refusal (`loadU`): what `Inst.load` runs. -/
def loadViaU (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome Val :=
  match sp with
  | ⟨0, []⟩ => m.loadU t p a
  | sp => do m.spaceCheck sp p; m.loadU t p a

/-- `loadViaU` with the address capture `bar` forbids (`loadUB`): what `Inst.load` runs. -/
def loadViaUB (m : Mem) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    Except Outcome Val :=
  match sp with
  | ⟨0, []⟩ => m.loadUB bar t p a
  | sp => do m.spaceCheck sp p; m.loadUB bar t p a

@[simp] theorem loadViaUB_nil (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaUB [] sp t p a = m.loadViaU sp t p a := by
  unfold loadViaUB loadViaU
  split <;> simp only [loadUB_nil]

/-- At the generic space, `loadViaUB` is `loadUB`. -/
@[simp] theorem loadViaUB_zero (m : Mem) (bar : List (Nat × Nat)) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaUB bar {} t p a = m.loadUB bar t p a := rfl

/-- `store` through a pointer of static space `sp.via` (`Inst.store`); `storeVia_generic` as for
`loadVia`. A store into a read-only space is UB through the block's kind: a global in such a space
is allocated `const` (`allocGlobal`, `Target.readOnly`), and `check` rejects writes to it. -/
def storeVia (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    Except Outcome Mem :=
  match sp with
  | ⟨0, []⟩ => m.store t p v a
  | sp => do m.spaceCheck sp p; m.store t p v a

/-! ## Allocation and frames -/

/-- The largest allocation is `2⁶³ - 1` bytes (`LangRef c46feed:3799-3800`). -/
def maxAlloc : Nat := 2 ^ 63

/-- `alloca`: a fresh stack block of `size` bytes owned by the innermost frame, initially dead iff
some `lifetime.start` uses it (a static fact, `LangRef c46feed:12338-12339`). Its contents are
poison. The size is `count × allocSize T`; a poison count is the caller's UB check
(`LangRef c46feed:12344`). Its address is decoded from the oracle's answer `c` (`alloc`). The stack
bytes are charged separately (`Mem.charge`, docs: memory, "The stack budget"). -/
def alloca (m : Mem) (size align : Nat) (startsDead : Bool) (c : Nat) :
    Except Outcome (Ptr × Mem) :=
  match m.frames with
  | [] => .error (.illFormed "alloca outside a function frame")
  | fr :: frs =>
    if maxAlloc ≤ size then ub "alloca of 2^63 bytes or more"
    else do
      let (p, m') ← m.alloc size align .stack (if startsDead then .dead else .alive) c
      return (p, { m' with frames := { fr with blks := p.blk :: fr.blks } :: frs })

/-- Enter a function: push an empty frame. Its depth is the old `frames.length`. -/
def pushFrame (m : Mem) : Mem := { m with frames := { usedAt := m.used } :: m.frames }

/-- Leave a function by `ret`, `resume` or unwinding: end exactly the blocks the innermost frame
owns (`LangRef c46feed:12325-12327`, "the memory is reclaimed"; dead, not freed: `endAll`, docs:
memory, "Lifetime") and give its stack bytes back. -/
def popFrame (m : Mem) : Except Outcome Mem :=
  match m.frames with
  | [] => .error (.illFormed "return with no frame")
  | fr :: frs => .ok { m.endAll fr.blks with frames := frs, used := fr.usedAt }

/-- Hide (`true`) or reveal (`false`) the innermost frame's blocks: a `tail` call makes the
caller's stack inaccessible to the callee until it returns (docs: calls, "Tail calls"). -/
def setFrameHidden (m : Mem) (h : Bool) : Mem :=
  match m.frames with
  | [] => m
  | fr :: _ => fr.blks.foldl (fun m b => m.modifyMeta b fun k => { k with hidden := h }) m

/-- `llvm.stacksave`: a fresh zero-size token block owned by the frame (`LangRef c46feed:15557-15563`),
so the token round-trips through memory as a pointer; its address is decoded from `c`. -/
def stacksave (m : Mem) (c : Nat) : Except Outcome (Ptr × Mem) := do
  let (p, m') ← m.alloca 0 1 false c
  match m'.frames with
  | fr :: frs => return (p, { m' with frames := { fr with saves := (p.blk, m.used) :: fr.saves } :: frs })
  | [] => .error (.illFormed "stacksave outside a function frame")

/-- **`llvm.stackrestore` of an operand that is not a value `llvm.stacksave` returned**: poison or
a pointer without provenance. LangRef says what restoring a saved value does ("When an
`llvm.stackrestore` intrinsic is executed with a value saved from `llvm.stacksave`, it effectively
restores the state of the stack", `LangRef c46feed:15557-15560`) and gives no rule for another
operand, so the answer is `unsupported`. -/
def restoreNotToken : Outcome := .unsupported "stackrestore of a poison or provenance-less token"

/-- **`llvm.stackrestore` of a pointer that is not a live token of the current frame**: a token of
another frame, one an earlier restore cut back, or any other block. `unsupported`, as
`restoreNotToken`. -/
def restoreNotLive : Outcome :=
  .unsupported "stackrestore of a token that is not live in the current frame"

/-- **`llvm.lifetime.start` of an `alloca` that an `llvm.stackrestore` popped**: LangRef makes a
dead object alive again at the address it was allocated with (`LangRef c46feed:24660-24672`), and
the restore pops the `alloca`s allocated after the save (`LangRef c46feed:15560-15562`), so a later
block may hold that address; no text says whether a popped object may start again, and LLVM 23.1.6
reads no claim into it (its verifier asks only that the operand be an `alloca`). `unsupported`. -/
def startRestored : Outcome :=
  .unsupported "lifetime.start of an alloca that an llvm.stackrestore popped: LangRef gives no rule"

/-- `llvm.stackrestore tok`: end every block of the frame allocated after `tok` (dead, not freed:
`endAll`; "this pops any `alloca` blocks from the stack that were allocated after the
`llvm.stacksave`", `LangRef c46feed:15560-15562`) and give their stack bytes back. `unsupported`
if `tok` is not a live token of the current frame (`restoreNotToken`, `restoreNotLive`). -/
def stackrestore (m : Mem) (tok : PPtr) : Except Outcome Mem := do
  let t ← match tok with
    | .val t => pure t
    | _ => .error restoreNotToken
  match m.frames with
  | [] => .error (.illFormed "stackrestore outside a function frame")
  | fr :: frs =>
    match fr.saves.find? (·.1 = t.blk), fr.blks.idxOf? t.blk with
    | some (_, u), some i =>
      return { m.endAll (fr.blks.take i) with
        frames := { fr with blks := fr.blks.drop i,
                            saves := fr.saves.dropWhile (·.1 ≠ t.blk) } :: frs,
        used := u }
    | _, _ => .error restoreNotLive

/-- A block may become alive at its address: no alive block overlaps it (disjointness is checked
whenever a block becomes alive, `overlap_iff_starts_inside`; docs: pointers, "Admissible layouts and
address reuse"). -/
def Vacant (m : Mem) (k : BlockMeta) : Prop := ∀ r ∈ m.occupied, Layout.Disjoint k.addr.toNat k.size r

instance (m : Mem) (k : BlockMeta) : Decidable (m.Vacant k) := by unfold Vacant; infer_instance

/-- **Block `b` (record `k`) is the newest and starts at or above the mark below it**: every other
block ends at or below its address (`Marked`), so it is vacant (`Mem.Marked.vacant`,
`IR/Memory/Wf.lean`). The bump-pointer case of `lifetime.start`, decided without the alive
ranges. -/
def NewestVacant (m : Mem) (b : Nat) (k : BlockMeta) : Prop :=
  b + 1 = m.blocks.size ∧ m.mark ≤ k.addr.toNat

instance (m : Mem) (b : Nat) (k : BlockMeta) : Decidable (m.NewestVacant b k) := by
  unfold NewestVacant; infer_instance

/-- `llvm.lifetime.start p` / `llvm.lifetime.end p` (`LangRef c46feed:24637-24703`): `p` is an
`alloca` of the running function (`Module.wf`). On a block of the current frame, start makes it
alive with poison contents (also when it is already alive); end makes it dead (a no-op on a dead
block). A poison `p` has no effect.

A dead block outside the current frame is one an `llvm.stackrestore` of this activation popped
(`stackrestore` drops it from the frame, and a marker names no other activation's `alloca`): end
leaves the memory as it is, as on any dead `alloca` (`LangRef c46feed:24702-24703`), and start is
`unsupported` (`startRestored`). A marker on any other block (alive outside the frame, or freed)
is UB.

A dead block keeps the address it was allocated with (`LangRef c46feed:24671-24672`), and a block
allocated while it was dead may have taken it. If an alive block overlaps it when it starts, the
layout drawn so far is not admissible for this run, whose admissible set is therefore empty:
`oom`, as at allocation (docs: pointers, "Admissible layouts and address reuse"). The all-zero
oracle never gets there (bump allocation). The newest block at or above the mark needs no look at
the alive ranges (`NewestVacant`; with `Marked`, the test is `k.live = .alive ∨ m.Vacant k`,
`revive_iff`). -/
def lifetime (m : Mem) (start : Bool) (p : PPtr) : Except Outcome Mem :=
  match p with
  | .poison => .ok m
  | .noprov _ .. => ub "lifetime marker on a pointer without provenance"
  | .val q =>
    match m.frames, m.meta? q.blk with
    | fr :: _, some k =>
      if q.blk ∈ fr.blks ∧ k.live ≠ .freed then
        if start then
          if k.live = .alive ∨ m.NewestVacant q.blk k ∨ m.Vacant k then
            .ok { m.setLive q.blk .alive with contents := eraseRange m.contents q.blk 0 k.size }
          else .error .oom
        else .ok (m.setLive q.blk .dead)
      else if k.live = .dead then
        if start then .error startRestored else .ok m
      else ub "lifetime marker on an object that is not a live alloca of this frame"
    | _, _ => ub "lifetime marker on an object that is not a live alloca of this frame"

/-! ## Heap (docs: library functions, "Heap blocks and allocator families") -/

/-- `malloc`/`new` of `size` bytes aligned to `align`: a fresh alive heap block at the address
decoded from `c`, or null when the oracle's answer `succeed` is `false` or the size is at least
`2⁶³`. -/
def malloc (m : Mem) (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) :
    Except Outcome (Ptr × Mem) :=
  if !succeed || maxAlloc ≤ size then .ok (Ptr.null, m)
  else m.alloc size align (.heap fam) .alive c

/-- `calloc(k, n)`: null on overflow of `k·n` (llubi `Library.cpp:100-103`), else as `malloc`
with zeroed contents. -/
def calloc (m : Mem) (k n : Nat) (succeed : Bool) (c : Nat) : Except Outcome (Ptr × Mem) := do
  let size := k * n
  if 2 ^ 64 ≤ size then return (Ptr.null, m)
  let (p, m') ← m.malloc .malloc size 16 succeed c
  if p = Ptr.null then return (p, m')
  return (p, m'.writeBytes p.blk 0 (List.replicate size (.ofBits 0)))

/-- **`free` or `realloc` of a pointer without provenance at a nonzero address**: `unsupported`, as
an access through one is (`noprovAccess`). -/
def noprovFree : Outcome :=
  .unsupported "free of a pointer without provenance (inttoptr): the block it is based on is not \
    tracked"

/-- `free`/`delete` of family `fam`: `free(null)` is a no-op; UB on poison, a nonzero offset, a
freed block, a non-heap block, or a block of another family (docs: library functions, "Heap blocks
and allocator families"). A pointer without provenance at a nonzero address is `unsupported`
(`noprovFree`): it may be based on a heap block's pointer (`LangRef c46feed:3869-3871`), which the
model does not track through integers. -/
def free (m : Mem) (fam : Fam) (p : PPtr) : Except Outcome Mem :=
  match p with
  | .poison => ub "free of a poison pointer"
  | .noprov a .. => if a = 0 then .ok m else .error noprovFree
  | .val q =>
    if q = Ptr.null then .ok m else
    match m.meta? q.blk with
    | none => ub "free of a block that does not exist"
    | some k =>
      if q.off ≠ 0 then ub "free of a pointer that is not the start of its block"
      else if k.live = .freed then ub "double free"
      else if k.kind ≠ .heap fam then ub "free of memory not allocated by this allocator family"
      else .ok (m.setLive q.blk .freed)

/-- **`realloc(p, 0)` of a non-null `p`, at the memory**: implementation-defined in C17 ("If the
size of the space requested is zero, the behavior is implementation-defined: either a null pointer
is returned to indicate an error, or the behavior is as if the size were some nonzero value, except
that the returned pointer shall not be used to access an object", 7.22.3p1; and whether the old
object is freed, 7.22.3.5p3), so the memory's own operation answers `unsupported`. The built-in
`realloc` decides that case before any request, as glibc does (it frees the block and returns null,
the named target fact `realloc-zero-frees`, `Libc`'s `realloc` arm), so no call of the C library
reaches this answer. -/
def reallocZero : Outcome := .unsupported "realloc to size 0: implementation-defined (C17 7.22.3p1)"

/-- `realloc(p, n)` (docs: library functions, "Heap blocks and allocator families"): `p = null` (or
the address 0 without provenance) is `malloc`; a pointer without provenance at a nonzero address is
`unsupported` (`noprovFree`); UB on poison or on a pointer that is not the start of a live `malloc`
block, whatever the size (C17 7.22.3.5p3; the built-in `realloc` answers `unsupported` first for the
start of a live heap block of another family, which only C++ tells apart: `Libc.freeGuard`);
then `n = 0` is `unsupported` (`reallocZero`, after the UB the standard decides); otherwise a
null answer leaves `p` alive, and a fresh block receives `min(size, n)` bytes while `p` is freed
(old pointers die with the block id, `LangRef c46feed:2135-2139`). The fresh block is placed as
if `p` were already freed, so it may take `p`'s addresses (LangRef, "Allocated Objects": "even if
the object is at the same location as the old one"). -/
def realloc (m : Mem) (p : PPtr) (n : Nat) (succeed : Bool) (c : Nat) :
    Except Outcome (Ptr × Mem) := do
  if p = .val Ptr.null ∨ p = .noprov 0 then return ← m.malloc .malloc n 16 succeed c
  let q ← match p with
    | .val q => pure q
    | .noprov _ .. => .error noprovFree
    | .poison => ub "realloc of a poison pointer"
  let k ← match m.meta? q.blk with
    | some k => if q.off = 0 ∧ k.kind = .heap .malloc ∧ k.live = .alive then pure k
                else ub "realloc of a pointer not returned by malloc"
    | none => ub "realloc of a block that does not exist"
  if n = 0 then .error reallocZero
  let (r, m') ← (m.setLive q.blk .freed).malloc .malloc n 16 succeed c
  if r = Ptr.null then return (r, m)
  return (r, m'.writeBytes r.blk 0 (m.readBytes q.blk 0 (min k.size n)))

/-! ## Bulk operations (`LangRef c46feed:16660-16879`) -/

/-- The `len`-byte ranges at `s` (in a block with metadata `ks`) and at `d` (metadata `kd`) start at
different addresses and overlap in the address space. Two blocks may share addresses once one of
them is dead (dead blocks occupy nothing; docs: pointers, "Admissible layouts and address reuse"),
so overlap is a matter of addresses, not of block ids. -/
def addrOverlap (ks kd : BlockMeta) (d s : Ptr) (len : Nat) : Prop :=
  let a := ks.addr.toNat + s.off.toNat
  let b := kd.addr.toNat + d.off.toNat
  a ≠ b ∧ a < b + len ∧ b < a + len

instance (ks kd : BlockMeta) (d s : Ptr) (len : Nat) : Decidable (addrOverlap ks kd d s len) := by
  unfold addrOverlap; infer_instance

/-- `addrOverlap` on the blocks' fixed fields (what the record request `fixedOf` answers). -/
def addrOverlapF (ks kd : Fixed) (d s : Ptr) (len : Nat) : Prop :=
  let a := ks.addr.toNat + s.off.toNat
  let b := kd.addr.toNat + d.off.toNat
  a ≠ b ∧ a < b + len ∧ b < a + len

instance (ks kd : Fixed) (d s : Ptr) (len : Nat) : Decidable (addrOverlapF ks kd d s len) := by
  unfold addrOverlapF; infer_instance

/-- **The first of two outcomes, decided UB first**: `e₁` if it is UB, else `e₂` if it is, else
`e₁` (the order of a bulk operation's operands, destination first). -/
def firstUB (e₁ e₂ : Outcome) : Outcome :=
  match e₁, e₂ with
  | .ub w, _ => .ub w
  | _, .ub w => .ub w
  | e, _ => e

/-- **One operand refused, the other checked**: a bulk operation whose operand's dereference
answered `e` (UB, or a refusal of a pointer without provenance, `noprovAccess`) answers the other
operand's UB first when `e` is not UB (the rule's order: UB the standard decides before a refusal),
else `e`. -/
def bulkRefusal {α β : Type} (e : Outcome) (other : Except Outcome α) : Except Outcome β :=
  match e, other with
  | .ub w, _ => .error (.ub w)
  | _, .error (.ub w) => .error (.ub w)
  | e, _ => .error e

/-- **The decided UB of a bulk operation's two dereferences**, the destination's first: a poison
pointer, or an address without provenance that is null, misaligned or wraps (`noprovAccess`);
nothing when neither is UB (a refusal is answered after the access checks, `bulkRefusal`). -/
def derefsUB (dst src : PPtr) (len : Nat) : Except Outcome Unit :=
  match deref dst len 1, deref src len 1 with
  | .error (.ub w), _ => .error (.ub w)
  | _, .error (.ub w) => .error (.ub w)
  | _, _ => .ok ()

/-- **The source check of a `memcpy`** whose destination check gave `kd`: the read check, except on
a dead source an alive block has reused (`reused`) whose range overlaps the destination's from
another address. That copy is UB (`addrOverlap`) whatever object the source pointer refers to, so
the UB comes before the read's refusal (`reusedRead`). -/
def copySrc (m : Mem) (kd : BlockMeta) (d s : Ptr) (len : Nat) : Except Outcome BlockMeta :=
  match m.check s len 1 .read with
  | .ok ks => .ok ks
  | .error e =>
    match m.meta? s.blk with
    | some ks =>
      if m.reused ks = true ∧ addrOverlap ks kd d s len then
        ub "memcpy with ranges overlapping in the address space"
      else .error e
    | none => .error e

/-- `llvm.memcpy`: copy `len` bytes, fragments and poison bits included. A zero length is a no-op
whatever the pointers; otherwise both ranges must be accessible, and must be equal or disjoint
(`LangRef c46feed:16699-16701`): two ranges in one block at different offsets, or two ranges at
different addresses (`addrOverlap`), that overlap are UB. Alignment attributes are the caller's
checks. **Decided UB first**: both operands are checked before either's refusal is answered (a
pointer without provenance, `bulkRefusal`; a source a `tail` call hides, `hiddenRead`, which the
destination's write check, run first, cannot give; a dead source whose addresses the destination
took, `copySrc`). -/
def memcpy (m : Mem) (dst src : PPtr) (len : Nat) : Except Outcome Mem :=
  if len = 0 then .ok m else
  match deref dst len 1, deref src len 1 with
  | .ok d, .ok s => do
    let kd ← m.check d len 1 .write
    let ks ← m.copySrc kd d s len
    if d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
      s.off.toNat < d.off.toNat + len
    then ub "memcpy with overlapping ranges"
    if addrOverlap ks kd d s len then ub "memcpy with ranges overlapping in the address space"
    return m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len)
  | .error e, .ok s => bulkRefusal e (m.check s len 1 .read)
  | .ok d, .error e => bulkRefusal e (m.check d len 1 .write)
  | .error e₁, .error e₂ => .error (firstUB e₁ e₂)

/-- `llvm.memmove`: as `memcpy`, overlap allowed (the bytes are read before any is written). -/
def memmove (m : Mem) (dst src : PPtr) (len : Nat) : Except Outcome Mem :=
  if len = 0 then .ok m else
  match deref dst len 1, deref src len 1 with
  | .ok d, .ok s => do
    let _ ← m.check d len 1 .write
    let ks ← m.check s len 1 .read
    return m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len)
  | .error e, .ok s => bulkRefusal e (m.check s len 1 .read)
  | .ok d, .error e => bulkRefusal e (m.check d len 1 .write)
  | .error e₁, .error e₂ => .error (firstUB e₁ e₂)

/-- `llvm.memset`: `len` copies of the byte `v` (poison bytes if `v` is poison). -/
def memset (m : Mem) (dst : PPtr) (v : PVal 8) (len : Nat) : Except Outcome Mem := do
  if len = 0 then return m
  let d ← deref dst len 1
  let _ ← m.check d len 1 .write
  let b := match v with | .val x => Byte.ofBits x | .poison => Byte.poison
  return m.writeBytes d.blk d.off.toNat (List.replicate len b)

/-! ## Module initialisation -/

/-- A global variable's block (`readOnly` for `constant`, and for a global in a read-only space,
`Target.readOnly`), alive forever, at the address decoded from `c`, with home space `space` (its
`addrspace`); `unnamed` for an `unnamed_addr` constant, whose address is not observable (LangRef
"Global Variables"; `Fixed.unnamed`), and of region `region` (a group's copy of a shared global in
a GPU launch, `allocShared`). Allocate every global and function first, then write the
initialisers, which may point to any of them. -/
def allocGlobal (m : Mem) (size align : Nat) (readOnly : Bool) (c : Nat) (unnamed : Bool := false)
    (space : AddrSpace := 0) (region : Region := .all) : Except Outcome (Ptr × Mem) :=
  m.alloc size align (if readOnly then .const else .global) .alive c unnamed false space region

/-- A zero-size, read-only code block: what a function pointer points to (docs: calls, "Function
pointers and code blocks"), `unnamed` for an `unnamed_addr` function (LangRef "Functions"), or a
label address (`label`, LangRef `blockaddress`; `Fixed.label`). Being zero-size, it may share its
address with any block (`LangRef c46feed:12327-12328`). -/
def allocFunc (m : Mem) (c : Nat) (unnamed label : Bool := false) : Except Outcome (Ptr × Mem) :=
  m.alloc 0 1 .func .alive c unnamed label

/-- Write a global's initialiser `v : t` over its whole block (read-only blocks included): the
value's bytes, with zero padding and zero past the value, or poison in every byte for an
initialiser `undef` or `poison` in every byte (`encodeInit`). A type without a memory
layout (a vector whose bits are not a whole number of bytes, `<3 x i1>`, `Ty.storable`; LangRef
leaves its layout unspecified) is `unsupported`, as for `load` and `store`: `Global.wf` accepts
it, so it must not be `illFormed`. -/
def initGlobal (m : Mem) (b : BlockId) (t : Ty) (v : Val) : Except Outcome Mem :=
  if ¬ t.storable then .error (.unsupported "global of a type without a memory layout") else
  match m.meta? b with
  | some k =>
    if t.admits v ∧ t.storeSize ≤ k.size then .ok (m.writeBytes b 0 (encodeInit t v k.size))
    else .error (.illFormed "global initialiser does not fit its type or block")
  | none => .error (.illFormed "initialiser for a block that does not exist")

/-- Record that unknown code may access block `b` (docs: calls, "Escape: what the environment can
reach"). -/
def escape (m : Mem) (b : BlockId) : Mem := m.modifyMeta b fun k => { k with escaped := true }

/-! ## Argument memory at a call boundary (docs: attributes and operand bundles, "byval copies") -/

/-- The `n` bytes a `byval` copy reads from `src` (LangRef `byval`: the copy "is interpreted as a
call to memcpy with the allocation size of the specified type"): none when `n = 0`, as `memcpy`;
otherwise `src` must be readable for `n` bytes at alignment `a`, else UB. `a` is the argument's
`align`, "the known alignment of the pointer specified to the call site" (LangRef `byval`),
checked as an access's alignment is: by the block's alignment and the offset, not by the address
the block happens to have. The bytes are copied as they are (padding, poison and pointer fragments
included). -/
def byvalBytes (m : Mem) (src : PPtr) (n a : Nat) : Except Outcome (List Byte) := do
  if n = 0 then return []
  let s ← deref src n a
  let k ← m.check s n a .read
  return m.bytesOf k s n

/-- A fresh block of `size` bytes holding `bs`, alive and owned by no frame: the `byval` copy of
a call argument, made by the caller before the call and ended when the call ends (`freeCopy`). Its
address is decoded from `c` (`alloc`); its record is marked as a copy (`Fixed.copy`), which is what
`freeCopy`'s guard reads. The mark is set on the fresh block before anything else sees it, so this
is the allocation with `copy` given (`allocCopy_eq_alloc`); it is written as `alloc` then the mark
so that the operation decomposes into the allocation every other site uses. -/
def allocCopy (m : Mem) (size align : Nat) (bs : List Byte) (c : Nat) :
    Except Outcome (Ptr × Mem) := do
  let (p, m) ← m.alloc size align .stack .alive c
  return (p, (m.markCopy p.blk).writeBytes p.blk 0 bs)

/-- The bytes `[o, size)` of block `b` made poison (forgotten, as never-written bytes are): the
memory a `dead_on_return`/`dead_on_unwind` argument leaves dead at the callee's exit. -/
def poisonFrom (m : Mem) (b : BlockId) (o : Nat) : Mem :=
  match m.meta? b with
  | some k => { m with contents := eraseRange m.contents b o (k.size - o) }
  | none => m

/-- The bytes `[o, o + n)` of block `b` made poison (forgotten, as never-written bytes are). -/
def poisonRange (m : Mem) (b : BlockId) (o n : Nat) : Mem :=
  { m with contents := eraseRange m.contents b o n }

/-- The memory after the callee's exit poisons what a `dead_on_return`/`dead_on_unwind` pointer
argument `v` leaves dead (`IR.ParamAttrs.deadExtent`): the whole block it points into
(`n = none`), or the bytes `[v, v + N)` of the block (`n = some N`, `dead_on_return(N)`; modulo
`2^64`, as `initializesRuns`). Unchanged for a pointer without provenance, poison, or into a freed
or read-only block. -/
def poisonArg (m : Mem) (n : Option Nat) (v : Val) : Mem :=
  match v with
  | .ptr (.val p) =>
    match m.meta? p.blk with
    | some k =>
      if k.live == .freed || k.readOnly then m
      else match n with
        | none => m.poisonFrom p.blk 0
        | some n => (initializesRuns k.size p.off.toNat n).foldl
            (fun m (o, c) => m.poisonRange p.blk o c) m
    | none => m
  | _ => m

/-- The memory after a call ends the `byval` copy `v` it made (`IR.freeCopy`): the copy is dead, not
freed (`endAll`), as a frame's blocks at its pop. -/
def freeCopy (m : Mem) (v : Val) : Mem :=
  match v with
  | .ptr (.val p) => m.endAll [p.blk]
  | _ => m

/-- Hide (`true`) or reveal (`false`) block `b`: a function's `byval` copies are hidden with its
frame during a `tail` call it makes (`setFrameHidden`, LangRef `call`: the callee does not access
"byval arguments" of the caller). -/
def setHidden (m : Mem) (b : BlockId) (h : Bool) : Mem := m.modifyMeta b fun k => { k with hidden := h }

/-- Mark (`true`) or unmark (`false`) the blocks `bs` as hidden by a `tail` call that LLVM reads as
not accessing them (`BlockMeta.noModRef`): at the hide the IR `alloca`s of the hidden frame when the
call has no `byval` argument, at the reveal every block of the frame (`IR.markNoModRef`). -/
def setNoModRef (m : Mem) (bs : List BlockId) (v : Bool) : Mem :=
  bs.foldl (fun m b => m.modifyMeta b fun k => { k with noModRef := v }) m

/-! ## In-place forms of the memory operations (compiled code only)

The semantic monad runs a memory operation on the memory its state holds (`memWrite`, `liftMem`,
`IR/Sem/State.lean`), so in compiled code the operation updates a memory held twice and its write
copies the block records (and a path of the contents' tree map), at a cost that grows with the
memory. Each operation below is split into its checks (`…Ck`), which only read the memory, and
its write (`…W`), which cannot fail: the operation is its write mapped over its checks
(`…_split`, an equation for every memory, well formed or not). The monad's in-place forms
(`memWriteCW`, `liftMemCW`, `IR/Sem/State.lean`) run the checks on the state's memory and the
write on the memory taken out of the state, updated in place when nothing else holds it (not on
the logging and poisoning heaps, which keep the memory before the request); the `@[csimp]` lemma
of the requests (`memAccess_eq_fast`, `IR/Sem/Access.lean`) installs them in compiled code. Each
write reads what it needs of the memory before it updates it, which a memory held once needs to
be updated in place; what the write would read after an update, the checks return. No proof uses
these forms: the kernel reduces the operations themselves. -/

/-- The checks of `store`: the pointer it writes through. -/
def storeCk (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) : Except Outcome Ptr := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "store of a type without a memory layout")
  unless t.admits v do throw (.illFormed "store of a value of the wrong type")
  let _ ← m.check q t.storeSize a .write
  return q

/-- The write of `store`: `encode t v` at the pointer `q` its checks give. -/
def storeW (m : Mem) (t : Ty) (v : Val) (q : Ptr) : Mem :=
  m.writeBytes q.blk q.off.toNat (encode t v)

theorem store_split (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.store t p v a = m.storeW t v <$> m.storeCk t p v a := by
  unfold store storeCk
  cases deref p t.storeSize a with
  | error => rfl
  | ok q =>
    show (if t.storable = true then _ else _) =
      m.storeW t v <$> (if t.storable = true then _ else _)
    cases m.check q t.storeSize a .write <;> cases t.storable <;> cases t.admits v <;> rfl

/-- The checks of `storeVia`: the address-space check, then `store`'s. -/
def storeViaCk (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    Except Outcome Ptr :=
  match sp with
  | ⟨0, []⟩ => m.storeCk t p v a
  | sp => do m.spaceCheck sp p; m.storeCk t p v a

theorem storeVia_split (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.storeVia sp t p v a = m.storeW t v <$> m.storeViaCk sp t p v a := by
  have key : ∀ x : Except Outcome Unit, (do x; m.store t p v a) =
      m.storeW t v <$> (do x; m.storeCk t p v a) := by
    intro x
    cases x with
    | error => rfl
    | ok => exact store_split m t p v a
  rcases sp with ⟨_ | via, _ | ⟨r, rs⟩⟩
  · exact store_split m t p v a
  · exact key _
  · exact key _
  · exact key _

/-- The checks of `lifetime`: nothing to do (a poison pointer, or the end of a block an
`llvm.stackrestore` popped), or the block and, for a start, its size. -/
def lifetimeCk (m : Mem) (start : Bool) (p : PPtr) :
    Except Outcome (Option (BlockId × Option Nat)) :=
  match p with
  | .poison => .ok none
  | .noprov _ .. => ub "lifetime marker on a pointer without provenance"
  | .val q =>
    match m.frames, m.meta? q.blk with
    | fr :: _, some k =>
      if q.blk ∈ fr.blks ∧ k.live ≠ .freed then
        if start then
          if k.live = .alive ∨ m.NewestVacant q.blk k ∨ m.Vacant k then
            .ok (some (q.blk, some k.size))
          else .error .oom
        else .ok (some (q.blk, none))
      else if k.live = .dead then
        if start then .error startRestored else .ok none
      else ub "lifetime marker on an object that is not a live alloca of this frame"
    | _, _ => ub "lifetime marker on an object that is not a live alloca of this frame"

/-- The write of `lifetime`: a start makes the block alive with poison contents (the contents
first, then the records), an end makes it dead. -/
def lifetimeW (m : Mem) : Option (BlockId × Option Nat) → Mem
  | none => m
  | some (b, some n) => ({ m with contents := eraseRange m.contents b 0 n }).setLive b .alive
  | some (b, none) => m.setLive b .dead

theorem lifetime_split (m : Mem) (start : Bool) (p : PPtr) :
    m.lifetime start p = m.lifetimeW <$> m.lifetimeCk start p := by
  unfold lifetime lifetimeCk
  cases p with
  | poison => rfl
  | noprov => rfl
  | val q =>
    dsimp only
    cases m.frames with
    | nil => cases m.meta? q.blk <;> rfl
    | cons fr frs =>
      cases m.meta? q.blk with
      | none => rfl
      | some k =>
        dsimp only
        by_cases h1 : q.blk ∈ fr.blks ∧ k.live ≠ .freed
        · rw [ite_eq_left h1, ite_eq_left h1]
          cases start with
          | false => rfl
          | true =>
            by_cases h2 : k.live = .alive ∨ m.NewestVacant q.blk k ∨ m.Vacant k
            · rw [ite_eq_left h2, ite_eq_left h2]; rfl
            · rw [ite_eq_right h2, ite_eq_right h2]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h3 : k.live = .dead
          · rw [ite_eq_left h3, ite_eq_left h3]; cases start <;> rfl
          · rw [ite_eq_right h3, ite_eq_right h3]; rfl

/-- The checks of `free`: the block to free (`none`: `free(null)`, a no-op). -/
def freeCk (m : Mem) (fam : Fam) (p : PPtr) : Except Outcome (Option BlockId) :=
  match p with
  | .poison => ub "free of a poison pointer"
  | .noprov a .. => if a = 0 then .ok none else .error noprovFree
  | .val q =>
    if q = Ptr.null then .ok none else
    match m.meta? q.blk with
    | none => ub "free of a block that does not exist"
    | some k =>
      if q.off ≠ 0 then ub "free of a pointer that is not the start of its block"
      else if k.live = .freed then ub "double free"
      else if k.kind ≠ .heap fam then ub "free of memory not allocated by this allocator family"
      else .ok (some q.blk)

/-- The write of `free`: the block freed. -/
def freeW (m : Mem) : Option BlockId → Mem
  | none => m
  | some b => m.setLive b .freed

theorem free_split (m : Mem) (fam : Fam) (p : PPtr) :
    m.free fam p = m.freeW <$> m.freeCk fam p := by
  unfold free freeCk
  cases p with
  | poison => rfl
  | noprov a =>
    dsimp only
    by_cases h : a = 0
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  | val q =>
    dsimp only
    by_cases h0 : q = Ptr.null
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
      cases m.meta? q.blk with
      | none => rfl
      | some k =>
        dsimp only
        by_cases h1 : q.off ≠ 0
        · rw [ite_eq_left h1, ite_eq_left h1]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : k.live = .freed
          · rw [ite_eq_left h2, ite_eq_left h2]; rfl
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : k.kind ≠ .heap fam
            · rw [ite_eq_left h3, ite_eq_left h3]; rfl
            · rw [ite_eq_right h3, ite_eq_right h3]; rfl

/-- The checks of `popFrame`: the innermost frame and the frames below it. -/
def popFrameCk (m : Mem) : Except Outcome (Frame × List Frame) :=
  match m.frames with
  | [] => .error (.illFormed "return with no frame")
  | fr :: frs => .ok (fr, frs)

/-- The write of `popFrame`: the frame's blocks ended (dead), the frame dropped, its stack bytes
given back. -/
def popFrameW (m : Mem) : Frame × List Frame → Mem
  | (fr, frs) => { m.endAll fr.blks with frames := frs, used := fr.usedAt }

theorem popFrame_split (m : Mem) : m.popFrame = m.popFrameW <$> m.popFrameCk := by
  unfold popFrame popFrameCk
  cases m.frames <;> rfl

/-- The block record `alloc` makes for an address `x`. -/
def allocMeta (size align : Nat) (kind : Kind) (live : Live) (x : Nat) (unnamed label : Bool)
    (space : AddrSpace) (region : Region) (copy : Bool) : BlockMeta :=
  { size, align, addr := BitVec.ofNat 64 x, kind, space, region, unnamed, label, copy,
    startsDead := live == .dead, live }

/-- The checks of `alloc`: the new block's address (`place`), `oom` when there is none. -/
def allocCk (m : Mem) (live : Live) (size align c : Nat) : Except Outcome Nat :=
  match m.place live size align c with
  | some x => .ok x
  | none => .error .oom

/-- The write of `alloc`: the new block at the address `x` its checks give (`newBlockIP`). -/
def allocW (m : Mem) (size align : Nat) (kind : Kind) (live : Live) (unnamed label : Bool)
    (space : AddrSpace) (region : Region) (copy : Bool) (x : Nat) : Ptr × Mem :=
  m.newBlockIP (allocMeta size align kind live x unnamed label space region copy)

theorem alloc_split (m : Mem) (size align : Nat) (kind : Kind) (live : Live) (c : Nat)
    (unnamed label : Bool) (space : AddrSpace) (region : Region) (copy : Bool) :
    m.alloc size align kind live c unnamed label space region copy =
      m.allocW size align kind live unnamed label space region copy <$>
        m.allocCk live size (max align 1) c := by
  unfold alloc allocCk
  cases m.place live size (max align 1) c <;> rfl

/-- `allocGlobal` split through `alloc_split`. -/
theorem allocGlobal_split (m : Mem) (size align : Nat) (readOnly : Bool) (c : Nat)
    (unnamed : Bool) (space : AddrSpace) (region : Region) :
    m.allocGlobal size align readOnly c unnamed space region =
      m.allocW size align (if readOnly then .const else .global) .alive unnamed false space region
        false <$> m.allocCk .alive size (max align 1) c :=
  alloc_split ..

/-- `allocFunc` split through `alloc_split`. -/
theorem allocFunc_split (m : Mem) (c : Nat) (unnamed label : Bool) :
    m.allocFunc c unnamed label =
      m.allocW 0 1 .func .alive unnamed label 0 .all false <$> m.allocCk .alive 0 (max 1 1) c :=
  alloc_split ..

/-- The checks of `alloca`: the innermost frame, the frames below it, and the new block's
address. -/
def allocaCk (m : Mem) (size align : Nat) (startsDead : Bool) (c : Nat) :
    Except Outcome (Frame × List Frame × Nat) :=
  match m.frames with
  | [] => .error (.illFormed "alloca outside a function frame")
  | fr :: frs =>
    if maxAlloc ≤ size then ub "alloca of 2^63 bytes or more"
    else (fun x => (fr, frs, x)) <$>
      m.allocCk (if startsDead then .dead else .alive) size (max align 1) c

/-- The write of `alloca`: the new block, owned by the innermost frame. -/
def allocaW (m : Mem) (size align : Nat) (startsDead : Bool) : Frame × List Frame × Nat → Ptr × Mem
  | (fr, frs, x) =>
    match m.allocW size align .stack (if startsDead then .dead else .alive) false false 0 .all false
        x with
    | (p, m') => (p, { m' with frames := { fr with blks := p.blk :: fr.blks } :: frs })

theorem alloca_split (m : Mem) (size align : Nat) (startsDead : Bool) (c : Nat) :
    m.alloca size align startsDead c = m.allocaW size align startsDead <$>
      m.allocaCk size align startsDead c := by
  unfold alloca allocaCk
  cases m.frames with
  | nil => rfl
  | cons fr frs =>
    dsimp only
    by_cases h : maxAlloc ≤ size
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h, alloc_split]
      cases m.allocCk (if startsDead then .dead else .alive) size (max align 1) c <;> rfl

/-- The checks of `malloc`: the address of the new block (`none`: the null result). -/
def mallocCk (m : Mem) (size align : Nat) (succeed : Bool) (c : Nat) :
    Except Outcome (Option Nat) :=
  if !succeed || maxAlloc ≤ size then .ok none
  else match m.place .alive size (max align 1) c with
    | some x => .ok (some x)
    | none => .error .oom

/-- The write of `malloc`: the new block at the address its checks give (`newBlockIP`). -/
def mallocW (m : Mem) (fam : Fam) (size align : Nat) : Option Nat → Ptr × Mem
  | none => (Ptr.null, m)
  | some x => m.newBlockIP (allocMeta size align (.heap fam) .alive x false false 0 .all false)

theorem malloc_split (m : Mem) (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) :
    m.malloc fam size align succeed c =
      m.mallocW fam size align <$> m.mallocCk size align succeed c := by
  unfold malloc mallocCk alloc
  by_cases h : (!succeed || maxAlloc ≤ size) = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]
    cases m.place .alive size (max align 1) c <;> rfl

/-- The checks of `calloc`: the address of the new block (`none`: the null result, on an overflow
of `k·n` or as `malloc`'s). -/
def callocCk (m : Mem) (k n : Nat) (succeed : Bool) (c : Nat) : Except Outcome (Option Nat) :=
  if 2 ^ 64 ≤ k * n then .ok none else m.mallocCk (k * n) 16 succeed c

/-- The write of `calloc`: `malloc`'s write, then the contents zeroed unless the result is null
(the new block's id is null when the memory has no block, `newBlock`). -/
def callocW (m : Mem) (k n : Nat) (x : Option Nat) : Ptr × Mem :=
  let r := m.mallocW .malloc (k * n) 16 x
  if r.1 = Ptr.null then (r.1, r.2)
  else (r.1, r.2.writeBytes r.1.blk 0 (List.replicate (k * n) (.ofBits 0)))

theorem calloc_split (m : Mem) (k n : Nat) (succeed : Bool) (c : Nat) :
    m.calloc k n succeed c = m.callocW k n <$> m.callocCk k n succeed c := by
  unfold calloc callocCk
  by_cases h : 2 ^ 64 ≤ k * n
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]
    rw [malloc_split]
    cases m.mallocCk (k * n) 16 succeed c with
    | error => rfl
    | ok x =>
      by_cases hp : (m.mallocW .malloc (k * n) 16 x).1 = Ptr.null
      · show (if _ then _ else _) = Except.ok (if _ then _ else _)
        rw [ite_eq_left hp, ite_eq_left hp]; rfl
      · show (if _ then _ else _) = Except.ok (if _ then _ else _)
        rw [ite_eq_right hp, ite_eq_right hp]; rfl

/-- The checks of `allocCopy`: the new block's address (`alloc`'s). -/
def allocCopyCk (m : Mem) (size align c : Nat) : Except Outcome Nat :=
  m.allocCk .alive size (max align 1) c

/-- The write of `allocCopy`: `alloc`'s write, then the copy mark and the bytes. -/
def allocCopyW (m : Mem) (size align : Nat) (bs : List Byte) (x : Nat) : Ptr × Mem :=
  match m.allocW size align .stack .alive false false 0 .all false x with
  | (p, m') => (p, (m'.markCopy p.blk).writeBytes p.blk 0 bs)

theorem allocCopy_split (m : Mem) (size align : Nat) (bs : List Byte) (c : Nat) :
    m.allocCopy size align bs c = m.allocCopyW size align bs <$> m.allocCopyCk size align c := by
  unfold allocCopy allocCopyCk
  rw [alloc_split]
  cases m.allocCk .alive size (max align 1) c <;> rfl

/-- The checks of `stacksave`: `alloca`'s for the zero-size token block, and the stack bytes in use
before it (`used`, which the write would otherwise read after the new block). -/
def stacksaveCk (m : Mem) (c : Nat) : Except Outcome ((Frame × List Frame × Nat) × Nat) :=
  (·, m.used) <$> m.allocaCk 0 1 false c

/-- The write of `stacksave`: the token block, owned by the innermost frame, which notes it with
the bytes in use `u`. -/
def stacksaveW (m : Mem) : (Frame × List Frame × Nat) × Nat → Ptr × Mem
  | ((fr, frs, x), u) =>
    match m.allocW 0 1 .stack .alive false false 0 .all false x with
    | (p, m') => (p, { m' with frames :=
        { fr with blks := p.blk :: fr.blks, saves := (p.blk, u) :: fr.saves } :: frs })

theorem stacksave_split (m : Mem) (c : Nat) :
    m.stacksave c = m.stacksaveW <$> m.stacksaveCk c := by
  unfold stacksave stacksaveCk
  rw [alloca_split]
  cases m.allocaCk 0 1 false c with
  | error => rfl
  | ok a => obtain ⟨fr, frs, x⟩ := a; rfl

/-- The checks of `stackrestore`: the innermost frame, the frames below it, the token's block,
its index among the frame's blocks and the bytes in use when it was saved. -/
def stackrestoreCk (m : Mem) (tok : PPtr) :
    Except Outcome (Frame × List Frame × BlockId × Nat × Nat) := do
  let t ← match tok with
    | .val t => pure t
    | _ => .error restoreNotToken
  match m.frames with
  | [] => .error (.illFormed "stackrestore outside a function frame")
  | fr :: frs =>
    match fr.saves.find? (·.1 = t.blk), fr.blks.idxOf? t.blk with
    | some (_, u), some i => return (fr, frs, t.blk, i, u)
    | _, _ => .error restoreNotLive

/-- The write of `stackrestore`: the frame's blocks allocated after the token ended (dead), the
frame cut back to it, its stack bytes given back. -/
def stackrestoreW (m : Mem) : Frame × List Frame × BlockId × Nat × Nat → Mem
  | (fr, frs, b, i, u) =>
    { m.endAll (fr.blks.take i) with
      frames := { fr with blks := fr.blks.drop i, saves := fr.saves.dropWhile (·.1 ≠ b) } :: frs,
      used := u }

theorem stackrestore_split (m : Mem) (tok : PPtr) :
    m.stackrestore tok = m.stackrestoreW <$> m.stackrestoreCk tok := by
  unfold stackrestore stackrestoreCk
  cases tok with
  | poison => rfl
  | noprov => rfl
  | val t =>
    simp only [pure_bind]
    cases m.frames with
    | nil => rfl
    | cons fr frs =>
      dsimp only
      cases fr.saves.find? (·.1 = t.blk) with
      | none => cases fr.blks.idxOf? t.blk <;> rfl
      | some su => obtain ⟨_, u⟩ := su; cases fr.blks.idxOf? t.blk <;> rfl

/-- A block's liveness leaves the high-water mark: `setLive` keeps every address and size. -/
theorem hwm_setLive (m : Mem) (b : BlockId) (l : Live) : (m.setLive b l).hwm = m.hwm := by
  unfold hwm setLive modifyMeta
  simp only [Array.back?_eq_getElem?, Array.getElem?_modify, Array.size_modify]
  by_cases h : b = m.blocks.size - 1
  · simp only [h, ↓reduceIte]
    cases m.blocks[m.blocks.size - 1]? <;> rfl
  · simp only [h, ↓reduceIte]

/-- A block's liveness leaves the bump pointer (`floor`). -/
theorem floor_setLive (m : Mem) (b : BlockId) (l : Live) : (m.setLive b l).floor = m.floor := by
  unfold floor setLive modifyMeta
  simp only [Array.back?_eq_getElem?, Array.getElem?_modify, Array.size_modify]
  by_cases h : b = m.blocks.size - 1
  · simp only [h, ↓reduceIte]
    cases m.blocks[m.blocks.size - 1]? <;> rfl
  · simp only [h, ↓reduceIte]

/-- **`place` of a new alive block as if block `b` were freed** (`place_setLive_freed`), read on
`m`: the high-water mark and the bump pointer are `m`'s (`hwm_setLive`, `floor_setLive`), and the
memory with `b` freed is built only where the alive ranges are read (`Layout.decode`), which the
bump-pointer case never reaches. -/
def placeFreed (m : Mem) (b : BlockId) (size align c : Nat) : Option Nat :=
  if Layout.Static layout size align c then
    if m.hwm ≤ c then some c
    else Layout.decode layout ((m.setLive b .freed).rivals .alive) m.floor size align c
  else
    let f := Layout.alignUp (Nat.lcm align layout.maxAlign) m.floor
    if Layout.Static layout size align f ∧ m.hwm ≤ f then some f
    else Layout.decode layout ((m.setLive b .freed).rivals .alive) m.floor size align c

theorem place_setLive_freed (m : Mem) (b : BlockId) (size align c : Nat) :
    (m.setLive b .freed).place .alive size align c = m.placeFreed b size align c := by
  unfold place placeFreed
  rw [hwm_setLive, floor_setLive]

/-- **What `realloc` does once its checks pass** (`reallocCk`, `reallocW`). -/
inductive ReallocStep where
  /-- A null pointer: `malloc`'s write at the address its checks give (`none`: the null result). -/
  | fresh (x : Option Nat)
  /-- The null result, the memory unchanged: no new block, or a new block whose id is the null one
  (a memory without blocks). -/
  | keep
  /-- Block `b` freed and a new block at address `x` receiving the bytes `bs`, read before the
  update. -/
  | move (b : BlockId) (x : Nat) (bs : List Byte)

/-- The checks of `realloc`: `realloc`'s own, in its order, the placement of the new block as if
the old one were freed (`placeFreed`), and the bytes the new block receives. -/
def reallocCk (m : Mem) (p : PPtr) (n : Nat) (succeed : Bool) (c : Nat) :
    Except Outcome ReallocStep := do
  if p = .val Ptr.null ∨ p = .noprov 0 then return .fresh (← m.mallocCk n 16 succeed c)
  let q ← match p with
    | .val q => pure q
    | .noprov _ .. => .error noprovFree
    | .poison => ub "realloc of a poison pointer"
  let k ← match m.meta? q.blk with
    | some k => if q.off = 0 ∧ k.kind = .heap .malloc ∧ k.live = .alive then pure k
                else ub "realloc of a pointer not returned by malloc"
    | none => ub "realloc of a block that does not exist"
  if n = 0 then .error reallocZero
  if !succeed || maxAlloc ≤ n then return .keep
  match m.placeFreed q.blk n (max 16 1) c with
  | none => .error .oom
  | some x =>
    if (⟨m.blocks.size, 0, []⟩ : Ptr) = Ptr.null then return .keep
    return .move q.blk x (m.readBytes q.blk 0 (min k.size n))

/-- The write of `realloc`: `malloc`'s, nothing, or the old block freed, the new block made
(`newBlockIP`) and the bytes written into it. -/
def reallocW (m : Mem) (n : Nat) : ReallocStep → Ptr × Mem
  | .fresh x => m.mallocW .malloc n 16 x
  | .keep => (Ptr.null, m)
  | .move b x bs =>
    let r := (m.setLive b .freed).newBlockIP
      (allocMeta n 16 (.heap .malloc) .alive x false false 0 .all false)
    (r.1, r.2.writeBytes r.1.blk 0 bs)

theorem realloc_split (m : Mem) (p : PPtr) (n : Nat) (succeed : Bool) (c : Nat) :
    m.realloc p n succeed c = m.reallocW n <$> m.reallocCk p n succeed c := by
  unfold realloc reallocCk
  by_cases h0 : p = .val Ptr.null ∨ p = .noprov 0
  · rw [ite_eq_left h0, ite_eq_left h0, malloc_split]
    cases m.mallocCk n 16 succeed c <;> rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  cases p with
  | poison => rfl
  | noprov => rfl
  | val q =>
    simp only [pure_bind]
    cases m.meta? q.blk with
    | none => rfl
    | some k =>
      dsimp only
      by_cases hc : q.off = 0 ∧ k.kind = .heap .malloc ∧ k.live = .alive
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; rfl
        simp only [hn, ↓reduceIte]
        unfold malloc
        by_cases hs : (!succeed || decide (maxAlloc ≤ n)) = true
        · rw [ite_eq_left hs, ite_eq_left hs]; rfl
        rw [ite_eq_right hs, ite_eq_right hs]
        unfold alloc
        rw [place_setLive_freed]
        cases m.placeFreed q.blk n (max 16 1) c with
        | none => rfl
        | some x =>
          have hsz : (m.setLive q.blk .freed).blocks.size = m.blocks.size := Array.size_modify
          by_cases hz : (⟨m.blocks.size, 0, []⟩ : Ptr) = Ptr.null
          · have hz' : (⟨(m.setLive q.blk .freed).blocks.size, 0, []⟩ : Ptr) = Ptr.null := by
              rw [hsz]; exact hz
            show (if _ then _ else _) = _ <$> (if _ then _ else _)
            simp only [newBlock, hz, hz', ↓reduceIte]; rfl
          · have hz' : ¬(⟨(m.setLive q.blk .freed).blocks.size, 0, []⟩ : Ptr) = Ptr.null := by
              rw [hsz]; exact hz
            show (if _ then _ else _) = _ <$> (if _ then _ else _)
            simp only [newBlock, hz, hz', ↓reduceIte]; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl

/-! ## The content operations through a reader of block records

A heap whose block records are not this array runs the content operations on a memory's contents
with the records read through a reader (`Rd`): the guessing heap keys them by block id and decodes
the fixed fields from the id (`IR/Concurrency/Bind/Guess.lean`). Each operation below is the one
above with `m.meta?` replaced by the reader, so at the memory's own reader it is that operation
(`check_eq_checkIn`, `load_eq_loadIn`, …); the contents are the memory's. A reader reads one record
at a time, not the alive ranges, so it cannot apply the reuse rule (`reused`): `checkIn` is `check`
without it, the same on a write and on a memory with no reused block (`NoReuse`). -/

/-- **A reader of block records**: the record of a block id, if the block exists. -/
abbrev Rd := BlockId → Option BlockMeta

/-- The fixed fields of block `b` through the reader `rd` (`fixedOf`). -/
def Rd.fixed (rd : Rd) (b : BlockId) : Option Fixed := (rd b).map (·.fixed)

/-- The liveness of block `b` through the reader `rd` (`livenessOf`), without the reuse rule, which
a reader cannot decide (`reused` false). -/
def Rd.liveness (rd : Rd) (b : BlockId) : Liveness :=
  ((rd b).map fun k => ⟨k.live, k.hidden, false, k.noModRef⟩).getD ⟨.freed, false, false, false⟩

/-- `check` through the reader `rd`, without the reuse rule (`reused`); `checkZero` for an access of
no byte, as in `check`. -/
def checkIn (rd : Rd) (p : Ptr) (n a : Nat) (acc : Access) : Except Outcome BlockMeta :=
  if p.blk = 0 then ub "null pointer dereference" else
  match rd p.blk with
  | none => ub "access to a block that does not exist"
  | some k =>
    if n = 0 then
      (checkZero k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ p a acc).map fun _ => k
    else if k.live = .freed then ub "use after free"
    else if acc = .write ∧ k.hidden then ub "store to a caller's stack during a tail call"
    else if acc = .write ∧ k.live = .dead then ub "store to a stack object outside its lifetime"
    else if acc = .write ∧ k.readOnly then ub "store to read-only memory"
    else if k.size < p.off.toNat + n then ub "out-of-bounds access"
    else if ¬ k.alignsFor p a then ub "misaligned access"
    else if k.hidden ∧ k.noModRef then ub tailAllocaMsg
    else if k.hidden then .error hiddenRead
    else .ok k

/-- `check` is `checkIn` at the memory's own reader, then the reuse rule (`reused`). -/
theorem check_eq_checkIn (m : Mem) (p : Ptr) (n a : Nat) (acc : Access) :
    m.check p n a acc =
      (checkIn m.meta? p n a acc).bind fun k =>
        if acc = .read ∧ m.reused k then .error reusedRead else .ok k := by
  unfold check checkIn
  by_cases h0 : p.blk = 0
  · simp only [h0, ↓reduceIte] <;> rfl
  · simp only [h0, ↓reduceIte]
    cases m.meta? p.blk with
    | none => rfl
    | some k =>
      dsimp only
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte]
        unfold checkZero
        have hz : zeroRefused k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ p acc ↔
            zeroRefused k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ p acc := Iff.rfl
        simp only [hz]
        repeat' split
        all_goals first | rfl | simp_all [Except.bind, Except.map]
      · simp only [hn, ↓reduceIte]
        repeat' split
        all_goals first | rfl | simp_all [Except.bind]

/-- On a write, `check` is `checkIn` at the memory's own reader: a write to a dead block is UB
before the reuse rule. -/
theorem check_write_eq_checkIn (m : Mem) (p : Ptr) (n a : Nat) :
    m.check p n a .write = checkIn m.meta? p n a .write := by
  unfold check checkIn
  by_cases h0 : p.blk = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    cases m.meta? p.blk with
    | none => rfl
    | some k =>
      dsimp only
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte]
        unfold checkZero
        have hz : zeroRefused k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ p .write ↔
            zeroRefused k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ p .write := Iff.rfl
        simp only [hz]
        repeat' split
        all_goals first | rfl | simp_all
      · simp only [hn, ↓reduceIte]
        repeat' split
        all_goals first | rfl | simp_all

/-- On a memory with no reused block (`NoReuse`), `check` is `checkIn` at its own reader. -/
theorem check_eq_checkIn_of {m : Mem} (h : m.NoReuse) (p : Ptr) (n a : Nat) (acc : Access) :
    m.check p n a acc = checkIn m.meta? p n a acc := by
  unfold check checkIn
  by_cases h0 : p.blk = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    cases hk : m.meta? p.blk with
    | none => rfl
    | some k =>
      have hr := h p.blk k hk
      dsimp only
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte]
        unfold checkZero
        have hz : zeroRefused k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ p acc ↔
            zeroRefused k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ p acc := Iff.rfl
        simp only [hz]
        repeat' split
        all_goals first | rfl | simp_all
      · simp only [hn, ↓reduceIte]
        repeat' split
        all_goals first | rfl | simp_all

/-- `spaceCheck` through the reader `rd`. -/
def spaceCheckIn (rd : Rd) (sp : AccSpace) (p : PPtr) : Except Outcome Unit :=
  match p with
  | .val q =>
    if q.blk = 0 then
      if sp.via = 0 then .ok ()
      else .error (.unsupported s!"access through the null pointer of address space {sp.via}, \
        where an object may sit at address 0")
    else match rd q.blk with
    | some k =>
      if !AddrSpace.reaches sp.via k.space then
        ub "access through an address space that does not reach the object's"
      else if sp.excludes k.space then
        ub "!noalias.addrspace: the object is allocated in an excluded address space"
      else .ok ()
    | none => .ok ()
  | .noprov a .. =>
    if a = 0 ∧ sp.via ≠ 0 then .error (.unsupported s!"access through the address 0 of address \
      space {sp.via}, where an object may sit")
    else .ok ()
  | .poison => .ok ()

theorem spaceCheck_eq_spaceCheckIn (m : Mem) : m.spaceCheck = spaceCheckIn m.meta? := rfl

/-- `loadBytes` through the reader `rd`: pointer fragments resolved by the fixed fields it reads. -/
def loadBytesIn (rd : Rd) (t : Ty) (bs : List Byte) : List Byte :=
  loadBytesBy (Fixed.resolveByte rd.fixed) t bs

/-- `load` of `m`'s contents through the reader `rd`. -/
def loadIn (rd : Rd) (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome Val := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "load of a type without a memory layout")
  let k ← checkIn rd q t.storeSize a .read
  return decode t (loadBytesIn rd t (m.bytesOf k q t.storeSize))

theorem load_eq_loadIn {m : Mem} (h : m.NoReuse) (t : Ty) (p : PPtr) (a : Nat) :
    m.load t p a = loadIn m.meta? m t p a := by
  unfold load loadIn
  simp only [check_eq_checkIn_of h] <;> rfl

/-- `loadU` of `m`'s contents through the reader `rd`. -/
def loadUIn (rd : Rd) (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome Val := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "load of a type without a memory layout")
  let k ← checkIn rd q t.storeSize a .read
  let bs := m.bytesOf k q t.storeSize
  if let some e := Fixed.loadRefusal rd.fixed t bs then throw e
  return decode t (loadBytesIn rd t bs)

theorem loadU_eq_loadUIn {m : Mem} (h : m.NoReuse) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadU t p a = loadUIn m.meta? m t p a := by
  unfold loadU loadUIn
  simp only [check_eq_checkIn_of h] <;> rfl

/-- `store` into `m`'s contents through the reader `rd`. -/
def storeIn (rd : Rd) (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) : Except Outcome Mem := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "store of a type without a memory layout")
  unless t.admits v do throw (.illFormed "store of a value of the wrong type")
  let _ ← checkIn rd q t.storeSize a .write
  return m.writeBytes q.blk q.off.toNat (encode t v)

theorem store_eq_storeIn (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.store t p v a = storeIn m.meta? m t p v a := by
  unfold store storeIn
  simp only [check_write_eq_checkIn] <;> rfl

/-- `loadVia` through the reader `rd`. -/
def loadViaIn (rd : Rd) (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    Except Outcome Val :=
  match sp with
  | ⟨0, []⟩ => loadIn rd m t p a
  | sp => do spaceCheckIn rd sp p; loadIn rd m t p a

theorem loadVia_eq_loadViaIn {m : Mem} (h : m.NoReuse) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadVia sp t p a = loadViaIn m.meta? m sp t p a := by
  unfold loadVia loadViaIn load loadIn
  simp only [check_eq_checkIn_of h] <;> rfl

/-- `loadViaU` through the reader `rd`. -/
def loadViaUIn (rd : Rd) (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    Except Outcome Val :=
  match sp with
  | ⟨0, []⟩ => loadUIn rd m t p a
  | sp => do spaceCheckIn rd sp p; loadUIn rd m t p a

/-- `loadUIn` with the address capture `bar` forbids (`loadUB` through the reader `rd`). -/
def loadUBIn (rd : Rd) (m : Mem) (bar : List (Nat × Nat)) (t : Ty) (p : PPtr) (a : Nat) :
    Except Outcome Val := do
  let q ← deref p t.storeSize a
  unless t.storable do throw (.unsupported "load of a type without a memory layout")
  let k ← checkIn rd q t.storeSize a .read
  let bs := m.bytesOf k q t.storeSize
  if let some e := Fixed.loadRefusal rd.fixed t bs then throw e
  if Fixed.loadAddrBarred bar t bs then throw addrBarredRead
  return decode t (loadBytesIn rd t bs)

@[simp] theorem loadUBIn_nil (rd : Rd) (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    loadUBIn rd m [] t p a = loadUIn rd m t p a := by
  simp only [loadUBIn, loadUIn, Fixed.loadAddrBarred_nil, Bool.false_eq_true, ↓reduceIte]

/-- `loadViaUIn` with the address capture `bar` forbids (`loadUBIn`). -/
def loadViaUBIn (rd : Rd) (m : Mem) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (p : PPtr)
    (a : Nat) : Except Outcome Val :=
  match sp with
  | ⟨0, []⟩ => loadUBIn rd m bar t p a
  | sp => do spaceCheckIn rd sp p; loadUBIn rd m bar t p a

@[simp] theorem loadViaUBIn_nil (rd : Rd) (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    loadViaUBIn rd m [] sp t p a = loadViaUIn rd m sp t p a := by
  unfold loadViaUBIn loadViaUIn
  split <;> simp only [loadUBIn_nil]

theorem loadViaU_eq_loadViaUIn {m : Mem} (h : m.NoReuse) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaU sp t p a = loadViaUIn m.meta? m sp t p a := by
  unfold loadViaU loadViaUIn loadU loadUIn
  simp only [check_eq_checkIn_of h] <;> rfl

/-- `storeVia` through the reader `rd`. -/
def storeViaIn (rd : Rd) (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    Except Outcome Mem :=
  match sp with
  | ⟨0, []⟩ => storeIn rd m t p v a
  | sp => do spaceCheckIn rd sp p; storeIn rd m t p v a

theorem storeVia_eq_storeViaIn (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.storeVia sp t p v a = storeViaIn m.meta? m sp t p v a := by
  unfold storeVia storeViaIn store storeIn
  simp only [check_write_eq_checkIn] <;> rfl

/-- `memcpy` on `m`'s contents through the reader `rd`. -/
def memcpyIn (rd : Rd) (m : Mem) (dst src : PPtr) (len : Nat) : Except Outcome Mem :=
  if len = 0 then .ok m else
  match deref dst len 1, deref src len 1 with
  | .ok d, .ok s => do
    let kd ← checkIn rd d len 1 .write
    let ks ← checkIn rd s len 1 .read
    if d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
      s.off.toNat < d.off.toNat + len
    then ub "memcpy with overlapping ranges"
    if addrOverlap ks kd d s len then ub "memcpy with ranges overlapping in the address space"
    return m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len)
  | .error e, .ok s => bulkRefusal e (checkIn rd s len 1 .read)
  | .ok d, .error e => bulkRefusal e (checkIn rd d len 1 .write)
  | .error e₁, .error e₂ => .error (firstUB e₁ e₂)

/-- Without reuse, a `memcpy`'s source check is the read check. -/
theorem copySrc_of_noReuse {m : Mem} (h : m.NoReuse) (kd : BlockMeta) (d s : Ptr) (len : Nat) :
    m.copySrc kd d s len = m.check s len 1 .read := by
  unfold copySrc
  split
  · rename_i hc; exact hc.symm
  · rename_i e hc
    split
    · rename_i ks hk; simp [h _ _ hk, hc]
    · exact hc.symm

theorem memcpy_eq_memcpyIn {m : Mem} (h : m.NoReuse) (dst src : PPtr) (len : Nat) :
    m.memcpy dst src len = memcpyIn m.meta? m dst src len := by
  unfold memcpy memcpyIn
  simp only [copySrc_of_noReuse h, check_eq_checkIn_of h] <;> rfl

/-- `memmove` on `m`'s contents through the reader `rd`. -/
def memmoveIn (rd : Rd) (m : Mem) (dst src : PPtr) (len : Nat) : Except Outcome Mem :=
  if len = 0 then .ok m else
  match deref dst len 1, deref src len 1 with
  | .ok d, .ok s => do
    let _ ← checkIn rd d len 1 .write
    let ks ← checkIn rd s len 1 .read
    return m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len)
  | .error e, .ok s => bulkRefusal e (checkIn rd s len 1 .read)
  | .ok d, .error e => bulkRefusal e (checkIn rd d len 1 .write)
  | .error e₁, .error e₂ => .error (firstUB e₁ e₂)

theorem memmove_eq_memmoveIn {m : Mem} (h : m.NoReuse) (dst src : PPtr) (len : Nat) :
    m.memmove dst src len = memmoveIn m.meta? m dst src len := by
  unfold memmove memmoveIn
  simp only [check_eq_checkIn_of h] <;> rfl

/-- `memset` on `m`'s contents through the reader `rd`. -/
def memsetIn (rd : Rd) (m : Mem) (dst : PPtr) (v : PVal 8) (len : Nat) : Except Outcome Mem := do
  if len = 0 then return m
  let d ← deref dst len 1
  let _ ← checkIn rd d len 1 .write
  let b := match v with | .val x => Byte.ofBits x | .poison => Byte.poison
  return m.writeBytes d.blk d.off.toNat (List.replicate len b)

theorem memset_eq_memsetIn (m : Mem) (dst : PPtr) (v : PVal 8) (len : Nat) :
    m.memset dst v len = memsetIn m.meta? m dst v len := by
  unfold memset memsetIn
  simp only [check_write_eq_checkIn] <;> rfl

/-- `byvalBytes` of `m`'s contents through the reader `rd`. -/
def byvalBytesIn (rd : Rd) (m : Mem) (src : PPtr) (n a : Nat) : Except Outcome (List Byte) := do
  if n = 0 then return []
  let s ← deref src n a
  let k ← checkIn rd s n a .read
  return m.bytesOf k s n

theorem byvalBytes_eq_byvalBytesIn {m : Mem} (h : m.NoReuse) (src : PPtr) (n a : Nat) :
    m.byvalBytes src n a = byvalBytesIn m.meta? m src n a := by
  unfold byvalBytes byvalBytesIn
  simp only [check_eq_checkIn_of h] <;> rfl

/-- `initGlobal` into `m`'s contents through the reader `rd`. -/
def initGlobalIn (rd : Rd) (m : Mem) (b : BlockId) (t : Ty) (v : Val) : Except Outcome Mem :=
  if ¬ t.storable then .error (.unsupported "global of a type without a memory layout") else
  match rd b with
  | some k =>
    if t.admits v ∧ t.storeSize ≤ k.size then .ok (m.writeBytes b 0 (encodeInit t v k.size))
    else .error (.illFormed "global initialiser does not fit its type or block")
  | none => .error (.illFormed "initialiser for a block that does not exist")

theorem initGlobal_eq_initGlobalIn (m : Mem) (b : BlockId) (t : Ty) (v : Val) :
    m.initGlobal b t v = initGlobalIn m.meta? m b t v := rfl

/-- Whether block `b` is hidden by a `tail` call, through the reader `rd` (`hiddenAt`). -/
def Rd.hidden (rd : Rd) (b : BlockId) : Bool := ((rd b).map (·.hidden)).getD false

/-- Whether block `b`'s hide is one LLVM reads as the call not accessing it, through the reader
`rd` (`noModRefAt`). -/
def Rd.noModRef (rd : Rd) (b : BlockId) : Bool := ((rd b).map (·.noModRef)).getD false

/-- **The reader with block `b`'s hide set aside**: what an access's other rules read, when the
hide's own rule is decided apart (a read-modify-write, `Mem.rmw`). -/
def Rd.unhide (rd : Rd) (b : BlockId) : Rd :=
  fun b' => (rd b').map fun k => if b' = b then { k with hidden := false } else k

/-- **The records check of a read-modify-write at `p`**, through the reader `rd`: the pointer's
dereference, then the read check with the hide set aside (`Rd.unhide`), which `Mem.rmw` runs before
it reads (`IR/Memory/Atomic.lean`) and the guessing heap before it guesses the bytes (`gRmw`). The
write is checked by the `store` of an update that writes; on a hidden block the operation is UB if
it writes and `unsupported` if it only reads (`Mem.rmwHidden`). -/
def rmwCheckIn (rd : Rd) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome BlockMeta := do
  let q ← deref p t.storeSize a
  checkIn (rd.unhide q.blk) q t.storeSize a .read

/-- `rmwCheckIn` through the memory's own records. -/
def rmwCheck (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : Except Outcome BlockMeta :=
  rmwCheckIn m.meta? t p a

theorem rmwCheck_eq_rmwCheckIn (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.rmwCheck t p a = rmwCheckIn m.meta? t p a := rfl

end Mem

end LLVM2Lean.IR
