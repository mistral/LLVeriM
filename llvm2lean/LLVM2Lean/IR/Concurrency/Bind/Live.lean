import LLVM2Lean.IR.Concurrency.Bind.Req
import FVM.Libraries.Memory.Binding.Liveness
import FVM.Libraries.SyncObjects.Allocator
import FVM.Core.Choice.Partial

/-!
# Address reuse judged on the graph: LLVM's liveness view

(docs: memory model and atomic orderings, "The bindings to the memory models"; memory model and
atomic orderings, "Tearing mixed sizes and scopes")

The Core judges address reuse on the graph of every prefix of a run (`Binding.addrOk`,
`FVM/Libraries/Memory/Binding/Liveness.lean`), through a **liveness view** of the labels: which
label marks a block's allocation, which locations are a block's liveness bytes, what a value written
there means, and each block's initial liveness and range; beside it, a **reuse rule** that names the
blocks a runtime manages and judges their reuse. This module gives LLVM's.

* **The allocation marker** is a no-op fence at mode `.na` naming its block at
  offset `0`, with a location of size zero (`markerLoc`, `markOfLoc`): it orders nothing and never
  races. The other no-op `.na` fences, an activation's entry and exit (`Bind/Nofree.lean`), name
  other offsets, and every atomic fence of a program has an atomic mode, so no other fence is read
  as a marker.
* **The liveness bytes** are the two bytes past every content byte (`recT`, `recE`,
  `Bind/ByteLab.lean`): the lifetime byte (alive or dead) and the end byte (live or gone). A byte is
  on when it holds `recLive`; every other value, poison included, is off, so a racing read that
  reads poison never makes a block more alive than it is.
* **Initial liveness** is the models' initial value (`llvmInit`): the end byte starts live, the
  lifetime byte alive unless the block starts dead (`Fixed.startsDead`).
* **Range and class** are decoded from the block id (`BlockId.fixed`,
  `IR/Memory/FixedCodec.lean`): the range is the block's address and size, in one address space; a
  block of kind `heap` is heap storage (`BlockClass`, `isHeapBlock`).
* **The reuse rule** (`llvmReuse`) is the C runtime's allocator synchronisation
  (`FVM.SyncObjects.allocatorRule`) over the heap blocks: it manages them, so the reuse of a heap block
  with another heap block is judged by `FVM.SyncObjects.AllocatorSync`, and every other pair (a
  `stack`, `global`, `const` or `func` block with any block) by the order (`Graph.AddrOk`).

**The judgement** (`llvmAddrOk`) is the Core's on every prefix of a run of an LLVM binding, with the
binding's model's happens-before: the order for every block (the per-prefix stack clause) and, as
the Core's reuse rule for the managed heap blocks, the C runtime's allocator synchronisation
(`FVM.SyncObjects.allocatorRule`, the heap clause: of two overlapping heap blocks, one's end, written
gone, is read by the other's allocation before its marker, so the list of reused blocks the
allocation reads is judged complete).

**What the guessing heap logs** (`Bind/Guess.lean`): every allocation's marker (`gMark`; a heap
block's after its acquiring reads of the end bytes of the heap blocks it reuses, drawn from the
oracle, `gHeapMark`); the end byte written gone by `free` (releasing) and by `pthread_exit`, after
its pops, for the blocks of the thread's stack and the `byval` copies of its pending calls
(`freeStack`); written `recHidden` (`recHiddenNMR` where LLVM exploits the hide) while a `tail`
call's callee runs in a frame of its own, and live
again when that frame is popped (`gHide`, `gPush`, `gPop`); the lifetime byte written by the
lifetime markers (`gLifetime`), and written dead by a frame's pop, `llvm.stackrestore` and a
`byval` copy's end (`gPop`, `gDead`), which so leave their blocks dead and their addresses free;
and both bytes read before every access to a block's contents (`gLiveCheck`). So the judgement
refuses the runs whose drawn addresses (`gPlace`, which reads no alive range) overlap alive blocks,
and a heap reuse whose allocation did not read the reused block's end. The step also checks a
block's liveness on the thread's own reader (`GThread.rd`: the ends it made itself, the blocks it
hides), which adds no UB over the log's.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! ## The allocation marker -/

/-- **The location an allocation marker names**: its block, at offset `0`, of size zero. -/
def markerLoc (b : BlockId) : AccLoc := { blk := b, off := 0, size := 0 }

/-- **The block a no-op fence marks**, if its location is a marker's (`markerLoc`): a fence at
mode `.na` naming a block other than the null block at offset `0`, of size zero. -/
def markOfLoc (m : AccMode) (x : AccLoc) : Option BlockId :=
  if m = .na ∧ x.off = 0 ∧ x.size = 0 ∧ x.blk ≠ 0 then some x.blk else none

@[simp] theorem markOfLoc_markerLoc {b : BlockId} (hb : b ≠ 0) :
    markOfLoc .na (markerLoc b) = some b := by
  simp [markOfLoc, markerLoc, hb]

/-- An atomic fence marks no block. -/
@[simp] theorem markOfLoc_atom (o : AtomicOrd) (s : SyncScope) (x : AccLoc) :
    markOfLoc (.atom o s) x = none := by
  simp [markOfLoc]

/-! ## The liveness view -/

/-- **The liveness byte a byte location is**, if any: the lifetime byte at `recBase`, the end byte
at `recBase + 1` (`recT`, `recE`). -/
def liveByteAt (c : ByteLoc) : Option (BlockId × LiveByte) :=
  if c.2 = recBase then some (c.1, .lifetime)
  else if c.2 = recBase + 1 then some (c.1, .ending)
  else none

@[simp] theorem liveByteAt_recT (b : BlockId) : liveByteAt (recT b) = some (b, .lifetime) := by
  simp [liveByteAt, recT]

@[simp] theorem liveByteAt_recE (b : BlockId) : liveByteAt (recE b) = some (b, .ending) := by
  simp [liveByteAt, recE, recBase]

/-- **A content byte is no liveness byte.** -/
theorem liveByteAt_of_lt {c : ByteLoc} (h : c.2 < recBase) : liveByteAt c = none := by
  have h₁ : c.2 ≠ recBase := by omega
  have h₂ : c.2 ≠ recBase + 1 := by omega
  simp [liveByteAt, h₁, h₂]

/-- **The liveness byte `k` of block `b`.** -/
def liveLoc (b : BlockId) : LiveByte → ByteLoc
  | .lifetime => recT b
  | .ending => recE b

/-- **A block's class for address reuse**: heap storage, the allocation functions', whose reuse with
another heap block the allocator's synchronisation judges (`FVM.SyncObjects.AllocatorSync`, through
`llvmReuse`), or any other block (a stack slot, a global), whose reuse the order judges
(`Graph.AddrOk`). -/
inductive BlockClass where
  /-- storage of the allocation functions -/
  | heap
  /-- any other block -/
  | stack
  deriving DecidableEq, Repr

/-- **A block's class for address reuse**: heap storage for a block of kind `heap`, any other block
otherwise, decoded from its id. -/
def blockClass (b : BlockId) : BlockClass :=
  match b.fixed.kind with
  | .heap _ => .heap
  | _ => .stack

/-- **Whether a block is heap storage** (`BlockClass.heap`): the blocks LLVM's reuse rule manages. -/
def isHeapBlock (b : BlockId) : Bool := blockClass b == .heap

/-- **A block's address range**: its address and size, decoded from its id. -/
def blockSpan (b : BlockId) : Span := { base := b.fixed.addr.toNat, size := b.fixed.size }

/-- **LLVM's liveness view** (module doc): an `.na` fence naming a block at offset `0` with size
zero marks its allocation; the liveness bytes are `recT` and `recE`, on when they hold `recLive`,
initially as `llvmInit` says; the range is decoded from the id. -/
def llvmLive {O : Type} : LiveView ByteMode ByteLoc Byte O BlockId where
  marker
    | .fence md => markOfLoc md.md md.acc
    | _ => none
  byteAt := liveByteAt
  on _ v := decide (v = recLive)
  init b k := decide (llvmInit (liveLoc b k) = recLive)
  span := blockSpan

/-- **The marker of block `b` in group `g`** is the label of the fence request naming
`markerLoc b`. -/
theorem llvmLive_marker {O : Type} {b : BlockId} (hb : b ≠ 0) (g : Nat) :
    (llvmLive (O := O)).marker (.fence { md := .na, grp := g, acc := markerLoc b, idx := 0 }) = some b :=
  markOfLoc_markerLoc hb

/-- **LLVM's allocation markers order nothing** (the view's law, `LiveView.MarkersOrderNothing`):
a marker is a fence at mode `.na`, which neither releases, acquires nor is sequentially consistent,
so it orders no pair of accesses either. -/
theorem llvmLive_markersOrderNothing {O : Type} : (llvmLive (O := O)).MarkersOrderNothing := by
  intro l b h
  cases l
  case fence md =>
    have hna : md.md = .na := by
      refine Classical.byContradiction fun hne => ?_
      simp [llvmLive, markOfLoc, hne] at h
    show Concurrency.ModeClass.rel md = false ∧ Concurrency.ModeClass.acq md = false ∧
      Concurrency.ModeClass.sc md = false ∧ ∀ k k', Concurrency.ModeClass.orders md k k' = false
    have hr : Concurrency.ModeClass.rel md = false := by
      show Concurrency.ModeClass.rel md.md = false; rw [hna]; rfl
    have ha : Concurrency.ModeClass.acq md = false := by
      show Concurrency.ModeClass.acq md.md = false; rw [hna]; rfl
    have hs : Concurrency.ModeClass.sc md = false := by
      show Concurrency.ModeClass.sc md.md = false; rw [hna]; rfl
    refine ⟨hr, ha, hs, fun k k' => ?_⟩
    show (k.isMemory && k'.isMemory && (Concurrency.ModeClass.sc md ||
      (decide (k = .read) && Concurrency.ModeClass.acq md) ||
      (decide (k' = .write) && Concurrency.ModeClass.rel md))) = false
    rw [hr, ha, hs]; simp
  all_goals simp [llvmLive] at h

/-- **Every block's end byte starts live.** -/
@[simp] theorem llvmLive_init_ending {O : Type} (b : BlockId) :
    (llvmLive (O := O)).init b .ending = true := by
  simp [llvmLive, liveLoc]

/-! ## The reuse rule and the judgement on every prefix -/

/-- **LLVM's reuse rule**: the C runtime's allocator synchronisation (`FVM.SyncObjects.allocatorRule`)
over the heap blocks (`isHeapBlock`). It manages the heap blocks and only them, so the order exempts
two heap blocks and judges every other pair; of two overlapping heap blocks, one's end, written
gone, is read by the other's allocation before its marker. -/
abbrev llvmReuse {O : Type} : ReuseRule ByteMode ByteLoc Byte O BlockId :=
  FVM.SyncObjects.allocatorRule llvmLive isHeapBlock

variable {O E : Type}

/-- **Address reuse judged on every prefix of a run of an LLVM binding** (`Binding.addrOk` through
`llvmLive`): on the graph of each prefix of the log, the order for every pair of blocks but two heap
blocks, and the allocator synchronisation for heap blocks (`llvmReuse`), with the binding's model's
happens-before (module doc). -/
def llvmAddrOk (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : RunModel (Ev E BAcc) :=
  (llvmBinding sm race obs).addrOk llvmLive llvmReuse

/-- **It is prefix-closed** (`Binding.addrOk_prefixClosed`). -/
theorem llvmAddrOk_prefixClosed (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : E → Option O) :
    PrefixClosed fun L => llvmAddrOk sm race obs (.fin L) :=
  (llvmBinding sm race obs).addrOk_prefixClosed llvmLive llvmReuse

/-- **It is decidable on a finite log** when the model's happens-before is
(`Binding.decAddrOk`, `FVM.SyncObjects.decAllocatorSync`). -/
def decLlvmAddrOk (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) [DecidableEq O] (hhb : ∀ G a c, Decidable (sm.hb G a c))
    (L : List (Ev E BAcc)) : Decidable (llvmAddrOk sm race obs (.fin L)) :=
  (llvmBinding sm race obs).decAddrOk (fun x y => Nat.decLt x y) hhb llvmLive llvmReuse
    (fun L' => FVM.SyncObjects.decAllocatorSync llvmLive isHeapBlock ((llvmBinding sm race obs).graph L'))
    L

end LLVM2Lean.IR
