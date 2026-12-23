import LLVM2Lean.IR.Concurrency.Bind.Judge

/-!
# Tests of `Bind/Live.lean` and `Bind/Nofree.lean`: address reuse and `nofree` on small logs

Hand-made logs of LLVM's byte events, judged on every prefix (`llvmAddrOk`, `llvmNofreeOk`): the
events the guessing heap logs (allocation markers, the end byte's writes and reads, an activation's
entry and exit; `Bind/Guess.lean`), written out small so that the judgements evaluate quickly.
The model is LLVM's default with a decidable happens-before (`syncHb`: program order, or a write
reaching a read in another thread, with program order around it), so the judgements evaluate.

* **Stack blocks** `sA` and `sB` share a range, `sC` is apart. A reuse of `sA`'s range by `sB` after
  `sA`'s end, on the main thread, is accepted whether another thread's allocation of `sC` comes
  before, between or after (`reuse₁`, `reuse₂`, `reuse₃`); `sA` and `sB` alive at once are rejected
  in both interleavings (`overlap₁`, `overlap₂`).
* **Heap blocks** `hA` and `hB` share a range. A reuse whose allocation reads `hA`'s end, written
  gone by `free`, before its marker is accepted (`heapRead`); without that read it is rejected
  (`heapNoRead`), and the order alone, which exempts two heap blocks, accepts it. A live stack block
  `sH` over the live `hA` is rejected in both interleavings (`stackHeap₁`, `stackHeap₂`): only two
  heap blocks are exempt.
* **`nofree`**: the main thread allocates `hA` and enters activation `7`; another thread frees `hA`
  and then writes `y`. When the main thread reads that write before the exit, the free happens
  before the exit and not before the entry: the verdict "violated" is accepted and "kept" is
  rejected (`nfSync`). Without the read, the reverse (`nfNoSync`). A free before the entry is not
  one during the call (`nfBefore`). A block the activation allocates after its entry and frees
  before its exit did not exist before the call (LangRef: "any memory allocation which existed
  before the call"): kept (`nfOwn`). Another thread's frame pop of a stack block made before the
  entry, synchronised before the exit, is a free like `free`'s (`nfPop`); the same thread hiding
  that block in a `tail` call (`recHidden`) frees nothing (`nfHide`). A free another thread made
  that reaches the exit only through the allocator's read of the freed block's end, when the
  activation allocates over its range, is a violation under the letter and none under LLVM's reading
  of `malloc`'s `nofree` (`allocCut`): the verdict takes the union, violated (`nfAlloc`). An allocator read
  before the entry keeps its edge: a block whose marker happens before the entry only through it
  existed before the call (`nfAllocBefore`, violated), and a free it reads happens before the entry
  (`nfReuseBefore`, kept).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.Live

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory

/-! ## The model and the deciders -/

/-- **Happens-before for the tests**: program order, or a write reaching a read of another thread,
with program order before the write and after the read. -/
def syncHb (G : Graph ByteMode ByteLoc Byte Empty) : Rel := fun a c =>
  G.sb a c ∨ ∃ w ∈ G.events, ∃ r ∈ G.events, (w = a ∨ G.sb a w) ∧ G.rf r = some w ∧
    (r = c ∨ G.sb r c)

instance decSyncHb (G : Graph ByteMode ByteLoc Byte Empty) (a c : Eid) :
    Decidable (syncHb G a c) := by
  have : ∀ x y, Decidable (G.sb x y) := fun x y => by unfold Graph.sb; infer_instance
  unfold syncHb; infer_instance

/-- LLVM's default model with `syncHb` as its happens-before. -/
abbrev tsm : SplitModel ByteMode ByteLoc Byte Empty :=
  { llvmDefaultModel (O := Empty) with hb := syncHb }

/-- No observable events. -/
abbrev tobs : Event → Option Empty := fun _ => none

/-- Address reuse on every prefix of `L`, decided. -/
def addrOkB (L : List (Ev Event BAcc)) : Bool :=
  @decide (llvmAddrOk tsm (llvmRaceRule RC11.rs20) tobs (.fin L))
    (decLlvmAddrOk tsm (llvmRaceRule RC11.rs20) tobs (fun G a c => decSyncHb G a c) L)

/-- `nofree` on every prefix of `L`, decided. -/
def nofreeOkB (L : List (Ev Event BAcc)) : Bool :=
  @decide (llvmNofreeOk tsm (llvmRaceRule RC11.rs20) tobs (.fin L))
    (decLlvmNofreeOk tsm (llvmRaceRule RC11.rs20) tobs (fun G a c => decSyncHb G a c) L)

/-! ## Blocks and events -/

/-- A stack block of 8 bytes at `addr`, at position `p`. -/
def stk (p addr : Nat) : BlockId :=
  BlockId.ofFixed p { size := 8, align := 8, addr := .ofNat 64 addr, kind := .stack }

/-- A heap block of 16 bytes at `addr`, at position `p`. -/
def hp (p addr : Nat) : BlockId :=
  BlockId.ofFixed p { size := 16, align := 16, addr := .ofNat 64 addr, kind := .heap .malloc }

def sA : BlockId := stk 1 4096
def sB : BlockId := stk 2 4096
def sC : BlockId := stk 3 8192
def hA : BlockId := hp 4 65536
def hB : BlockId := hp 5 65536
/-- A global byte, `y`. -/
def yB : BlockId :=
  BlockId.ofFixed 6 { size := 1, align := 1, addr := .ofNat 64 1024, kind := .global }
/-- A stack block over `hA`'s range. -/
def sH : BlockId := stk 7 65544

#guard blockClass sA == .stack && blockClass hA == .heap
#guard decide ((blockSpan sA).Overlap (blockSpan sB)) && !decide ((blockSpan sA).Overlap (blockSpan sC))
#guard decide ((blockSpan hA).Overlap (blockSpan hB))
#guard blockClass sH == .stack && decide ((blockSpan sH).Overlap (blockSpan hA))

/-- The byte mode of a one-byte access at `x` in group `g`. -/
def bm (md : AccMode) (g : Nat) (x : AccLoc) : ByteMode := { md := md, grp := g, acc := x, idx := 0 }

/-- Thread `t` marks block `b`'s allocation (group `g`). -/
def mark (t : Tid) (g : Nat) (b : BlockId) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (markerLoc b), none, none)))

/-- The location of block `b`'s end byte, as an access. -/
def endLoc (b : BlockId) : AccLoc := { blk := b, off := recBase + 1, size := 1 }

/-- Thread `t` writes block `b`'s end gone (a frame's pop, a `free`), at key `k`. -/
def endW (t : Tid) (g : Nat) (b : BlockId) (k : Nat) (md : AccMode := .na) : Ev Event BAcc :=
  (t, .mem (.write (recE b) Byte.poison (bm md g (endLoc b), none, some k)))

/-- Thread `t` hides block `b` in a `tail` call: its end written `recHidden`, at key `k`. -/
def hideW (t : Tid) (g : Nat) (b : BlockId) (k : Nat) : Ev Event BAcc :=
  (t, .mem (.write (recE b) recHidden (bm .na g (endLoc b), none, some k)))

/-- Thread `t` reads block `b`'s end from the write of key `k`. -/
def endR (t : Tid) (g : Nat) (b : BlockId) (k : Nat) (md : AccMode := .na) : Ev Event BAcc :=
  (t, .mem (.read (recE b) Byte.poison (bm md g (endLoc b), some k, none)))

/-- Thread `t` enters activation `a`. -/
def entry (t : Tid) (g a : Nat) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (entryLoc a), none, none)))

/-- Thread `t` leaves activation `a` with verdict `v` (`true`: violated). -/
def exit (t : Tid) (g a : Nat) (v : Bool) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (exitLoc a v), none, none)))

/-- Thread `t` writes `y` at key `k`. -/
def wrY (t : Tid) (g k : Nat) : Ev Event BAcc :=
  (t, .mem (.write (yB, 0) (Byte.ofBits 1) (bm .na g { blk := yB, off := 0, size := 1 }, none, some k)))

/-- Thread `t` reads `y` from the write of key `k`. -/
def rdY (t : Tid) (g k : Nat) : Ev Event BAcc :=
  (t, .mem (.read (yB, 0) (Byte.ofBits 1) (bm .na g { blk := yB, off := 0, size := 1 }, some k, none)))

/-! ## Stack blocks -/

/-- The main thread allocates `sA`, ends it, allocates `sB` over its range; thread `[0]` allocates
`sC` before, between or after. -/
def reuse₁ : List (Ev Event BAcc) := [mark [] 0 sA, endW [] 1 sA 0, mark [] 2 sB, mark [0] 0 sC]
def reuse₂ : List (Ev Event BAcc) := [mark [0] 0 sC, mark [] 0 sA, endW [] 1 sA 0, mark [] 2 sB]
def reuse₃ : List (Ev Event BAcc) := [mark [] 0 sA, mark [0] 0 sC, endW [] 1 sA 0, mark [] 2 sB]

#guard addrOkB reuse₁
#guard addrOkB reuse₂
#guard addrOkB reuse₃

/-- `sA` and `sB` alive at once, in both interleavings. -/
def overlap₁ : List (Ev Event BAcc) := [mark [] 0 sA, mark [0] 0 sB]
def overlap₂ : List (Ev Event BAcc) := [mark [0] 0 sB, mark [] 0 sA]

#guard !addrOkB overlap₁
#guard !addrOkB overlap₂

/-! ## Heap blocks -/

/-- The main thread allocates `hA` and frees it (a release); thread `[0]` reads `hA`'s end with
acquire, then allocates `hB` over its range. -/
def heapRead : List (Ev Event BAcc) :=
  [mark [] 0 hA, endW [] 1 hA 0 (.atom .release .system), endR [0] 0 hA 0 (.atom .acquire .system),
    mark [0] 1 hB]

/-- The same without the read of the end. -/
def heapNoRead : List (Ev Event BAcc) :=
  [mark [] 0 hA, endW [] 1 hA 0 (.atom .release .system), mark [0] 1 hB]

#guard addrOkB heapRead
#guard !addrOkB heapNoRead

/-- A live stack block over a live heap block, in both interleavings. -/
def stackHeap₁ : List (Ev Event BAcc) := [mark [] 0 hA, mark [0] 0 sH]
def stackHeap₂ : List (Ev Event BAcc) := [mark [0] 0 sH, mark [] 0 hA]

#guard !addrOkB stackHeap₁
#guard !addrOkB stackHeap₂

-- The order alone accepts `heapNoRead` (LLVM's rule manages the heap blocks, so the order exempts
-- two of them); the heap clause rejects it.
#guard
  let G := (llvmBinding tsm (llvmRaceRule RC11.rs20) tobs).graph heapNoRead
  @decide (G.AddrOk llvmLive llvmReuse (syncHb G))
    (G.decAddrOk llvmLive llvmReuse
      ((llvmBinding tsm (llvmRaceRule RC11.rs20) tobs).decCo (fun x y => Nat.decLt x y) _) (decSyncHb G)) &&
    !@decide (FVM.SyncObjects.AllocatorSync llvmLive isHeapBlock G)
      (FVM.SyncObjects.decAllocatorSync llvmLive isHeapBlock G)

/-! ## `nofree` -/

/-- The main thread allocates `hA` and enters activation `7`; thread `[0]` frees `hA` and writes
`y`; the main thread reads that write and leaves with verdict `v`. -/
def nfSync (v : Bool) : List (Ev Event BAcc) :=
  [mark [] 0 hA, entry [] 1 7, endW [0] 0 hA 0, wrY [0] 1 1, rdY [] 2 1, exit [] 3 7 v]

#guard nofreeOkB (nfSync true)
#guard !nofreeOkB (nfSync false)

/-- The same, the main thread not reading `y`: the free does not happen before the exit. -/
def nfNoSync (v : Bool) : List (Ev Event BAcc) :=
  [mark [] 0 hA, entry [] 1 7, endW [0] 0 hA 0, wrY [0] 1 1, exit [] 2 7 v]

#guard nofreeOkB (nfNoSync false)
#guard !nofreeOkB (nfNoSync true)

/-- A free that happens before the entry is not one during the call: thread `[0]` frees `hA` and
writes `y` before the main thread reads `y` and enters. -/
def nfBefore (v : Bool) : List (Ev Event BAcc) :=
  [mark [] 0 hA, endW [0] 0 hA 0, wrY [0] 1 1, rdY [] 1 1, entry [] 2 7, exit [] 3 7 v]

#guard nofreeOkB (nfBefore false)
#guard !nofreeOkB (nfBefore true)

/-- The main thread enters activation `7`, then allocates `hA` and frees it before its exit: the
block did not exist before the call (the marker does not happen before the entry). -/
def nfOwn (v : Bool) : List (Ev Event BAcc) :=
  [entry [] 0 7, mark [] 1 hA, endW [] 2 hA 0, exit [] 3 7 v]

#guard nofreeOkB (nfOwn false)
#guard !nofreeOkB (nfOwn true)

/-- Thread `[0]` allocates the stack block `sC` and writes `y`; the main thread reads it and enters
activation `7`; thread `[0]` pops its frame, writing `sC`'s end gone, and writes `y` again; the main
thread reads that write and leaves. The pop is a deallocation that happens before the exit and not
before the entry, of a block made before the entry: violated. -/
def nfPop (v : Bool) : List (Ev Event BAcc) :=
  [mark [0] 0 sC, wrY [0] 1 1, rdY [] 0 1, entry [] 1 7, endW [0] 2 sC 0, wrY [0] 3 2, rdY [] 2 2,
    exit [] 3 7 v]

#guard nofreeOkB (nfPop true)
#guard !nofreeOkB (nfPop false)

/-- The same, `sC` hidden by a `tail` call (`recHidden`) instead of popped: no deallocation,
kept. -/
def nfHide (v : Bool) : List (Ev Event BAcc) :=
  [mark [0] 0 sC, wrY [0] 1 1, rdY [] 0 1, entry [] 1 7, hideW [0] 2 sC 0, wrY [0] 3 2, rdY [] 2 2,
    exit [] 3 7 v]

#guard nofreeOkB (nfHide false)
#guard !nofreeOkB (nfHide true)

/-- The main thread allocates `hA` and enters activation `7`; thread `[0]` frees `hA` (a release);
inside the activation the main thread allocates `hB` over `hA`'s range, its allocator reading
`hA`'s end with acquire (`gHeapMark`), and leaves. Under the letter the free happens before the exit
through the allocator's synchronisation (C17 7.22.3p2), violated; read as internal to `malloc`
(`allocCut`), kept. The readings differ and the verdict takes their union: violated, which the step
answers `unsupported`. Address reuse reads the edge too. -/
def nfAlloc (v : Bool) : List (Ev Event BAcc) :=
  [mark [] 0 hA, entry [] 1 7, endW [0] 0 hA 0 (.atom .release .system),
    endR [] 2 hA 0 (.atom .acquire .system), mark [] 3 hB, exit [] 4 7 v]

#guard nofreeOkB (nfAlloc true)
#guard !nofreeOkB (nfAlloc false)
#guard addrOkB (nfAlloc true)

/-- A heap block at another address than `hA` and `hB`. -/
def hX : BlockId := hp 8 131072

/-- Thread `[0]` allocates `hX`, then frees `hA` (a release); the main thread allocates `hB` over
`hA`'s range, its allocator reading `hA`'s end with acquire, and enters activation `7`; thread `[0]`
frees `hX` and writes `y`; the main thread reads `y` and leaves. `hX`'s marker happens before the
entry only through the allocator's read, which comes before the entry and keeps its edge: a block
that existed before the call is freed before the exit and not before the entry, violated. -/
def nfAllocBefore (v : Bool) : List (Ev Event BAcc) :=
  [mark [0] 0 hX, endW [0] 1 hA 0 (.atom .release .system),
    endR [] 0 hA 0 (.atom .acquire .system), mark [] 1 hB, entry [] 2 7, endW [0] 2 hX 1,
    wrY [0] 3 2, rdY [] 3 2, exit [] 4 7 v]

#guard nofreeOkB (nfAllocBefore true)
#guard !nofreeOkB (nfAllocBefore false)

/-- The main thread allocates `hA`; thread `[0]` frees it (a release) and writes `y`; the main
thread allocates `hB` over `hA`'s range, its allocator reading `hA`'s end with acquire, enters
activation `7`, reads `y` and leaves. The free happens before the entry through the allocator's read, which
keeps its edge: no free during the call, kept. -/
def nfReuseBefore (v : Bool) : List (Ev Event BAcc) :=
  [mark [] 0 hA, endW [0] 0 hA 0 (.atom .release .system), wrY [0] 1 1,
    endR [] 1 hA 0 (.atom .acquire .system), mark [] 2 hB, entry [] 3 7, rdY [] 4 1, exit [] 5 7 v]

#guard nofreeOkB (nfReuseBefore false)
#guard !nofreeOkB (nfReuseBefore true)

-- A log with no marker, no liveness byte and no entry or exit is accepted by both judgements.
#guard addrOkB [wrY [] 0 0, rdY [0] 0 0] && nofreeOkB [wrY [] 0 0, rdY [0] 0 0]

end LLVM2Lean.Tests.IR.Concurrency.Bind.Live
