import LLVM2Lean.IR.Concurrency.Bind.Req
import LLVM2Lean.IR.Concurrency.Bind.XThread
import LLVM2Lean.IR.Memory.FixedCodec
import LLVM2Lean.IR.Concurrency.Bind.Draw
import LLVM2Lean.IR.Concurrency.LogHeap
import FVM.Libraries.Memory.Binding.Pool
import FVM.Core.Choice.Partial
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# The guessing heap: LLVM's threads over a binding's guessing memory

(docs: memory model and atomic orderings, "The bindings to the memory models"; memory model and
atomic orderings, "The heaps the semantics runs over")

The third instance of the heap class (`LShared`, `IR/Concurrency/Shared.lean`): **a heap whose reads
take their bytes from the oracle** (`GMem pick`), so that the pool runs LLVM's threads (`tprogG`,
`IR/Concurrency/Thread.lean`) over the LLVM bindings' guessing memory (`IR/Concurrency/Bind/
Req.lean`), and a binding's model judges the runs by their logs.

* **A logging heap whose log alone holds the contents**: `GMem pick` is the logging heap
  `LogHeap (GThread pick) BOp`. The thread part (`GThread`) holds a memory for the thread's stack
  and the bytes the running request has in place, the thread's counters of groups and blocks (`grp`,
  `nblk`), and what the thread knows of blocks itself: the liveness its own actions gave them
  (`ended`) and the blocks it hides (`hid`). **Nothing is shared beside the log**: the thread part's
  `LogPart.Sh` is `Unit`. An id encodes its block's fixed fields (`BlockId.ofFixed`,
  `IR/Memory/FixedCodec.lean`), so the thread's reader decodes them from the id (`GThread.rd`); a
  block's liveness as other threads left it is read from the log's liveness bytes. Ids are per
  thread: an id encodes the code of the thread that made the block and its index among that thread's
  blocks (`blockPos`), so an allocation reads no other thread's count, and the activation mark is
  the running thread's next position, which the mark test compares with a block id (`BlockId.since`,
  `CReq.since`). The heap's own code runs every request on the thread part (`gOwn`): the content
  requests on the memory's contents through the thread's reader (`Mem.loadViaIn`, …), the record
  requests on the thread part. The contents are not shared and are not what reads return: a choice
  reads the log alone (`Pick`), and `pickSC` takes each byte from the last write of it in the log
  (`lastByte`, `lastKey`).
* **Reads guess, after the record check.** A content request that reads (`load`, a
  read-modify-write, the source of a copy, a `byval` copy's bytes) first runs on the records
  (`recCheck`, `Mem.rmwCheckIn`): one they refuse throws before anything is issued, so a faulting
  access logs no content read. Otherwise it issues the binding's request for the bytes of its
  location (`BReq.read`, `BReq.upd`); the oracle's next internal answer, decoded by `pick` with the
  log in view, is its choice: each byte's value and the coherence key of the write it reads from; a
  request that writes, its coherence keys, one for all the bytes of an atomic request (`keyIx`), all
  from one internal answer of the oracle per request, read at the request (`issue`). The content
  request then runs on the memory with the guessed bytes in place, and the memory's own bytes are
  put back (`guessRead`, `gCopy`). A read-modify-write's update is the request's function of the
  bytes read (`gRmw`): what it writes, or nothing (a failed `cmpxchg`); its result or its error is
  computed after, from the bytes the oracle gave. A `writable` argument's store-back reads its bytes
  so too, then writes back exactly those, its masked bytes poison (`gStoreBack`), since the memory
  holds the thread's own writes and initialisers, not what other threads wrote. Every write's bytes
  are its request's value, bytes read through the oracle (a copy, a read-modify-write, a `byval`
  copy, a store-back), or poison.
* **Writes are logged with byte labels.** A request that writes runs on the memory, then issues one
  write request per access the logging heap would log for it (`CReq.labelsIn`,
  `IR/Concurrency/LogHeap.lean`), with the bytes written; the binding's accesses are one per byte
  (`BReq.accs`), the group of each request the thread's next one (`grpNext`): `grpOf` of the
  thread's code and its count of groups, so distinct accesses, of one thread or of two, have
  distinct groups (`grpOf_inj`).
* **Block records in the log**: each block has a lifetime byte and an end byte
  past its contents (`recT`, `recE`, `Bind/ByteLab.lean`). An allocation logs its marker, a no-op
  `.na` fence naming its block (`gMark`), a heap block's after it reads, with acquire, the end byte
  of each heap block it reuses, drawn from the oracle (`gHeapMark`: the allocator synchronisation
  of C and C++); `free` reads its block's end byte and writes it gone, releasing (`gFree`); a
  frame's pop, `llvm.stackrestore` and a `byval` copy's end write their blocks' lifetime bytes
  dead, as `llvm.lifetime.end` does: they end the blocks' lifetimes and free nothing (`gPop`,
  `gDead`); a thread's end (`pthread_exit`) writes the end bytes of its stack's blocks gone, after
  its pops: POSIX ends their storage (`freeStack`, `gEnds`); a `tail` call's hide writes them
  `recHidden` once a callee's frame is pushed, and live again when it is popped (`gHide`, `gPush`,
  `gPop`; a declaration pushes none, so the thread step refuses its `tail` call from a frame with
  stack objects, `tailDeclWhy`); the lifetime markers read both bytes and write the lifetime byte
  (`gLifetime`); an access
  to a block's contents first reads both (`gLiveCheck`): UB if the end byte is gone, UB stored to
  a dead block or into another thread's hidden frame, UB read from another thread's hidden frame
  where LLVM exploits the hide (`recHiddenNMR`, `Mem.tailAllocaMsg`), else `unsupported` read from
  either (`deadReadMsg`, `hiddenOtherMsg`); a `load` or `store` of no byte reads them too, UB where a
  sized one is (llubi's reading, `Mem.zeroUB`), defined in another thread's hidden frame
  (`zeroLiveRefused`, `zeroLiveRefusal`). A
  `nofree` activation logs its entry and its exit, the exit with a verdict drawn from the oracle
  (`gEnter`, `gExit`). The graph's judgements read these events (`llvmAddrOk`, `llvmNofreeOk`,
  `Bind/Judge.lean`). The thread's own reader is checked too (`GThread.rd`): UB if either it or the
  log says a block is not alive; the reader adds no UB, since it holds only the thread's own
  po-earlier actions, which the log read sees (`GThread.ended`).
* **The marks of a parameter's clauses across threads** (`Bind/XThread.lean`): a rooted activation
  (one `bindRoots` gave an id) logs its window's entry at its frame's push, then a mark per
  parameter with exact `noalias`, `nofree` or `nofreeobj` (`gPush`), and its window's exit
  (`gExit`); a request through a pointer with `arg` roots logs, after it, a root mark per root and
  per group the request took (`gRoots`, `CReq.rootMarks`). All are no-op `.na` fences. A run in
  which no activation is rooted logs none.
* **The kept mark**: the block of a global the localization refusal exempts (`Module.locKept`,
  `CReq.allocGlobal`'s `kept`) logs, after its marker, a no-op `.na` fence naming it (`gKeptMark`,
  `keptLoc`), which the check of GlobalOpt's localization reads (`KeptBlk`, `Bind/LocViol.lean`).
* **The log** (`LogHeap.log`) holds the operations issued, in order, as data (`BOp`); a step's
  memory events are the accesses of the operations it appended (`LShared.ext`, through
  `Logged.delta`). Every log of a pool run
  over the heap is therefore one the guessing memory reaches (`tprogG_greaches`, through the
  generic `Binding.reach_greaches_of_ext`, `FVM/Libraries/Memory/Binding/Pool.lean`): the
  obligations of a binding, stated on such logs (`Binding.Lawful`), apply to the runs of every
  LLVM program.

**Wake-up conditions always hold** (`LShared.shHeap` is `wakeHeap`, where `syncWordAt` reads no
word): a blocked thread may wake at any time. A condition read off the log would read the last
write in log order, but the coherence keys are choices, so a word's coherence-last write need not
be its log-last one, under SC as under RC11: a thread whose condition only the coherence-last write
satisfies would stay blocked, and the runs where it wakes, which may have UB, would be dropped.
Waking always drops none. It adds no wrong run either: every wait of the thread primitives
(`IR/Concurrency/ThreadLib.lean`) retries with an access after waking (a lock's `cmpxchg`, a guard's
read of its done byte) or is a condition wait, whose spurious wake-up POSIX allows; such a retry is
what a spinning implementation does, and the binding judges its access as any other. The cost: a
thread that waits forever (a deadlock) spins instead, so a deadlocked run is an infinite one.

**What is not logged, and how it is over-approximated** (the UB re-sweep's list):
* `printf`'s format reads and `%n` writes and the environment step act on the memory as a whole:
  the heap offers no whole memory (`LHeap.wholeL = none`), so they are `unsupported`;
* the end of an object's lifetime is logged as a write of its lifetime byte and as a plain write of
  poison over the whole block, so every access unordered with it races with it (and reads poison
  if it reads from it);
* the access policy's poison writes (`finalize`, `poisonArg`, `poisonParam`), a C string's read
  (`readCStr`, whose extent depends on the bytes read) and `realloc` (which reads the old block)
  are `unsupported` (their root-mark arms, `CReq.rootMarks`, are reached by no run here);
* a block whose fixed fields do not fit its id's code (`Fixed.Fits`: size, alignment, address space
  or region index of `2 ^ 64` or more), a thread's `2 ^ 64`-th block, and a region set after
  allocation (`setRegion`, which only a GPU launch's `byval` copy issues) are `unsupported`;
* a block another thread made counts as made before every activation of the running thread (the
  mark test, `BlockId.since`); where that reading alone would decide, the step answers
  `unsupported` (`HeapReg.othersBlock`): an access to such a stack block that only `memory(...)`'s
  exemption of allocas could allow (`StG.exemptUnknown`) (docs: threads and GPU launches, "A call's
  own allocas across threads"); a free that only a function's `nofree` forbids, of a block the heap
  places, is UB after the free request's own checks (`StG.fnNofreeOnly`, `fnNofreeWhy`), and of
  another thread's block `unsupported` at the step's end (`StG.freeAgeUnknown`, `fnNofreeAgeWhy`),
  so this heap's record reader, which does not see another thread's free, decides nothing there;
* the allocation and `lifetime.start` read no alive range (`gPlace`, `GThread.lifetime`): an
  overlap of alive blocks is not refused in the step but on the graph (`llvmAddrOk`);
* an `unordered` load or store in a module that spawns (`LogHeap.spawns`, from `Module.spawns` at
  the start, `gThreadsInit`) is `unsupported` (`gOrdered`), as on the logging and poisoning heaps
  (`CReq.unordered`, `CReq.unorderedMsg`): the models give it `monotonic`'s coherence, which
  LangRef says it lacks (`c46feed:4247-4248`), so judging it would drop runs.
An `unsupported` answer makes no claim on the run: it over-approximates both behaviours and UB.
A pointer without provenance reads and writes no block: its request runs on the records alone and
issues nothing.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory

/-! ## The log's operations -/

/-- **An operation of the guessing memory, as data**: a request with its choices, an update's
function replaced by what it gave. -/
inductive BOp where
  /-- a read of `x` with byte choices `c` -/
  | read (m : AccMode) (g : Nat) (x : AccLoc) (c : List BCh)
  /-- a write of `bs` to `x` at keys `k` (byte `i` at the `keyIx`-th: one key for an atomic
  write) -/
  | write (m : AccMode) (g : Nat) (x : AccLoc) (bs : List Byte) (k : List Nat)
  /-- an update of `x` with byte choices `c`, writing `wb` (none: a read at `mf`) at keys `k` -/
  | upd (m mf : AccMode) (g : Nat) (x : AccLoc) (wb : Option (List Byte)) (c : List BCh)
      (k : List Nat)
  /-- a fence naming the location `x` (an allocation's marker names its block) -/
  | fence (m : AccMode) (g : Nat) (x : AccLoc)

namespace BOp

/-- The operation of request `q` with choices `c`. -/
def of : {β : Type} → (q : BReq β) → q.Ch → BOp
  | _, .read m g x, c => .read m g x c
  | _, .write m g x bs, k => .write m g x bs k
  | _, .upd m mf g x f, (c, k) => .upd m mf g x (f (vals c x.size)) c k
  | _, .fence m g x, _ => .fence m g x

/-- A request and choices whose operation it is: an update's function the constant one. -/
def req : BOp → (β : Type) × (q : BReq β) × q.Ch
  | .read m g x c => ⟨_, .read m g x, c⟩
  | .write m g x bs k => ⟨_, .write m g x bs, k⟩
  | .upd m mf g x wb c k => ⟨_, .upd m mf g x (fun _ => wb), (c, k)⟩
  | .fence m g x => ⟨_, .fence m g x, ()⟩

/-- The accesses of an operation: its request's. -/
def accs (o : BOp) : List BAcc := o.req.2.1.accs o.req.2.2

/-- The operation logged for a request has the request's accesses. -/
theorem accs_of {β : Type} (q : BReq β) (c : q.Ch) : (of q c).accs = q.accs c := by
  cases q with
  | upd m mf g x f => obtain ⟨c, k⟩ := c; rfl
  | _ => rfl

/-- The coherence key of an operation that writes byte `c`, if it does: the one its accesses give
the byte (`keyIx`: an atomic operation's one key). -/
def wkeyAt (o : BOp) (c : ByteLoc) : Option Nat :=
  match o with
  | .write m _ x _ k => if x.Has c then some (k.getD (keyIx m (c.2 - x.off)) 0) else none
  | .upd m _ _ x (some _) _ k => if x.Has c then some (k.getD (keyIx m (c.2 - x.off)) 0) else none
  | _ => none

/-- The byte an operation writes at `c`, if it writes it. -/
def wbyteAt (o : BOp) (c : ByteLoc) : Option Byte :=
  match o with
  | .write _ _ x bs _ => if x.Has c then some (bs.getD (c.2 - x.off) Byte.poison) else none
  | .upd _ _ _ x (some wb) _ _ => if x.Has c then some (wb.getD (c.2 - x.off) Byte.poison) else none
  | _ => none

end BOp

/-- **The shared log of the guessing heap**: the operations issued, oldest first. -/
abbrev GLog := List BOp

/-- **How the heap draws a request's choices**: from the oracle's answer and the log, the only
part of the shared state a choice may read. -/
abbrev Pick := {β : Type} → (q : BReq β) → Nat → GLog → q.Ch

/-- The key of the last write of byte `c` in the log. -/
def lastKey (log : GLog) (c : ByteLoc) : Option Nat :=
  log.reverse.findSome? (·.wkeyAt c)

/-- The byte the last write of `c` in the log wrote; its initial value (`llvmInit`: poison for a
content byte, live for an end byte), if none. -/
def lastByte (log : GLog) (c : ByteLoc) : Byte :=
  (log.reverse.findSome? (·.wbyteAt c)).getD (llvmInit c)

/-- Each byte of `x` as the last write of it in the log left it, with that write's key. -/
def scChoices (log : GLog) (x : AccLoc) : List BCh :=
  (List.range x.size).map fun i => (lastByte log (x.byte i), lastKey log (x.byte i))

/-- **The sequentially consistent choices**: a read reads each byte from the last write of it in
the log, a write takes the log's length as its key (so coherence is log order). Over it the heap
runs as the logging heap does. It ignores the oracle's answer, so it is not redrawable
(`Pick.Redraw`); `pickSCO` is, and runs as it at the all-zero oracle. -/
def pickSC : Pick
  | _, .read _ _ x, _, log => scChoices log x
  | _, .write _ _ x _, _, log => List.replicate x.size log.length
  | _, .upd _ _ _ x _, _, log => (scChoices log x, List.replicate x.size log.length)
  | _, .fence .., _, _ => ()

/-- **A redrawable pick**: every choice is drawn from every log at some answer of
the oracle. The heap's requests draw again from another log over it (`heapRedraw_of_pick`), and so
does the thread step (`threadRedraw`, `tprogG_redrawLog`); and so do the bridge's draws (`Prog.RedrawOn`, `hD`
of `llvm_reports_relabel`): nothing else is shared (`tprogG_redrawOn`). -/
def Pick.Redraw (pick : Pick) : Prop :=
  ∀ {β : Type} (q : BReq β) (log : GLog) (c : q.Ch), ∃ n, pick q n log = c

/-- **The blind pick**: the answer decoded alone (`Drawn`), the log unread. -/
def pickO : Pick := fun q n _ => @Drawn.draw _ (Drawn.chDrawn q) n

/-- **The sequentially consistent pick, redrawable**: answer `0` takes `pickSC`'s choice, answer
`n + 1` the decoding of `n` (`Drawn`). Its all-zero oracle runs as `pickSC` does, so a run at
`pickSC` is a run at `pickSCO`. -/
def pickSCO : Pick := fun q n log =>
  match n with
  | 0 => pickSC q 0 log
  | n + 1 => @Drawn.draw _ (Drawn.chDrawn q) n

/-- The blind pick is redrawable. -/
theorem pickO_redraw : Pick.Redraw pickO := fun q _ c =>
  ⟨@Drawn.code _ (Drawn.chDrawn q) c, @Drawn.draw_code _ (Drawn.chDrawn q) c⟩

/-- `pickSCO` is redrawable. -/
theorem pickSCO_redraw : Pick.Redraw pickSCO := fun q _ c =>
  ⟨@Drawn.code _ (Drawn.chDrawn q) c + 1, @Drawn.draw_code _ (Drawn.chDrawn q) c⟩

/-- At answer `0`, `pickSCO` is `pickSC`. -/
@[simp] theorem pickSCO_zero {β : Type} (q : BReq β) (log : GLog) :
    pickSCO q 0 log = pickSC q 0 log := rfl

/-- `pickSC` ignores the answer. -/
theorem pickSC_answer {β : Type} (q : BReq β) (n : Nat) (log : GLog) :
    pickSC q n log = pickSC q 0 log := by
  cases q <;> rfl

/-! ## Block ids and groups, per thread -/

/-- **The radix of a block's index among its thread's blocks**: a thread makes at most
`blockRadix - 1` blocks (`GThread.alloc`), so its next index, which its activation mark encodes
(`gOwn`'s `actMark`), is below `blockRadix` too. -/
def blockRadix : Nat := 2 ^ 64

/-- **The position of the `n`-th block of the thread with code `t`**, below the fixed fields in its
id (`BlockId.ofFixed`): the index in the low digit (radix `blockRadix`), the thread's code above.
Positions are per thread: a thread's allocation reads no other thread's count. -/
def blockPos (t n : Nat) : Nat := n + blockRadix * t

/-- **The position a block id encodes** (`BlockId.ofFixed`): its digits above the fixed fields'. -/
def BlockId.pos (b : BlockId) : Nat := (b - 1) / fixedRadix

/-- The code of the thread that made block `b` (`blockPos`). -/
def BlockId.thread (b : BlockId) : Nat := BlockId.pos b / blockRadix

/-- The index of block `b` among its thread's blocks (`blockPos`). -/
def BlockId.index (b : BlockId) : Nat := BlockId.pos b % blockRadix

/-- **The group of the `n`-th access of the thread with code `t`** (`grpNext`): Cantor's pairing of
the count with the code (`Tid.pair`, here in closed form, `grpOf_eq_pair`). A thread's group reads
its own count and no other thread's, and two accesses get one group only when they are one
thread's at one count (`grpOf_inj`), with no bound on either: distinct accesses have distinct
groups. No tearing compares the source writes by access, their group with their thread and first
event (`Lab.aacc`: among joint sources, `Graph.NoTearJ`; in coherence, the default's,
`Graph.NoTearC`; `FVM/Libraries/Concurrency/Model/NoTear.lean`), so it no longer needs the group
to tell threads apart.
-/
def grpOf (t n : Nat) : Nat := (n + t) * (n + t + 1) / 2 + t

theorem two_mul_tri : ∀ s : Nat, 2 * Concurrency.Tid.tri s = s * (s + 1)
  | 0 => rfl
  | s + 1 => by
    have h := two_mul_tri s
    simp only [Concurrency.Tid.tri, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h ⊢
    omega

/-- `grpOf` is Cantor's pairing of the count with the code. -/
theorem grpOf_eq_pair (t n : Nat) : grpOf t n = Concurrency.Tid.pair n t := by
  have h := two_mul_tri (n + t)
  simp only [grpOf, Concurrency.Tid.pair]
  omega

/-- **Groups tell threads and counts apart.** -/
theorem grpOf_inj {t n t' n' : Nat} (h : grpOf t n = grpOf t' n') : t = t' ∧ n = n' := by
  have := congrArg Concurrency.Tid.unpair h
  simp only [grpOf_eq_pair, Concurrency.Tid.unpair_pair, Prod.mk.injEq] at this
  exact ⟨this.2, this.1⟩

namespace BlockId

/-- **The activation-mark test** (`CReq.since`, `HeapReg.since`): block `b` made by the thread
whose position `mark` is (the answer to `actMark`, `blockPos` of its code and its next index), at
or after it: the same thread's code, an index from the mark's on. A block of another thread is
never such a block, whenever it was made; where reading it as older alone would decide a verdict,
the step answers `unsupported` instead (`HeapReg.othersBlock`, `GThread.othersBlock`). It reads
the block id alone. -/
def since (mark : Nat) (b : BlockId) : Bool :=
  b != 0 && BlockId.thread b == mark / blockRadix && mark % blockRadix ≤ BlockId.index b

end BlockId

/-- The size of block `b` through the reader `rd`; `0` for a block that does not exist. -/
def Mem.Rd.size (rd : Mem.Rd) (b : BlockId) : Nat := ((rd b).map (·.size)).getD 0

/-- `Mem.rmw` on `m`'s contents through the reader `rd` (`Mem.loadIn`, `Mem.storeIn`), its records
check first (`Mem.rmwCheckIn`), the load's refusal last (`Mem.loadUIn`). On a block a `tail` call
hides, as `Mem.rmwHidden`: the value read with the hide set aside (`Mem.Rd.unhide`), then UB if the
update writes, else `Mem.hiddenRead`. -/
def Mem.rmwIn (rd : Mem.Rd) (m : Mem) (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) :
    Except Outcome (Val × Mem) := do
  let q ← Mem.deref p t.storeSize a
  let _ ← Mem.checkIn (rd.unhide q.blk) q t.storeSize a .read
  if rd.hidden q.blk then
    let old ← Mem.loadIn (rd.unhide q.blk) m t p a
    let (_, w) ← f rd.fixed old
    match w with
    | some _ => Mem.ub "store to a caller's stack during a tail call"
    | none => if rd.noModRef q.blk then Mem.ub Mem.tailAllocaMsg else .error Mem.hiddenRead
  else
    let old ← Mem.loadIn rd m t p a
    let (r, w) ← f rd.fixed old
    match w with
    | some v =>
      let m' ← Mem.storeIn rd m t p v a
      let _ ← Mem.loadUIn rd m t p a
      return (r, m')
    | none =>
      let _ ← Mem.loadUIn rd m t p a
      return (r, m)

/-! ## The heap -/

/-- **The size of a thread's arena**: `2 ^ 36` bytes. -/
def arenaSize : Nat := 2 ^ 36

/-- **Where the arena of the thread with code `t` starts** (`Tid.enc`): the arenas are disjoint,
and those of the codes below `2 ^ 11 - 1` lie below the layout's bound (`Mem.layout.top`,
`2 ^ 47`). -/
def arenaBase (t : Nat) : Nat := arenaSize * (t + 1)

/-- **The address of a new block** of `size` bytes aligned to `align` by the thread with code `t`,
its bump pointer at `bump`, from the oracle's answer `c`, with the bump pointer after it: `c` itself
if it passes the static part of admissibility (`Layout.Static`), the bump pointer unchanged; else
the thread's bump pointer in its arena (`arenaBase t`) rounded up, if the block passes the static
part there and fits the arena, the bump pointer moved past it; `none` otherwise (`oom`). It reads
the thread's own bump pointer and nothing else: no alive range and no other thread's block, so it
does a constant amount of work; disjointness is the judgement's. -/
def gPlace (t bump size align c : Nat) : Option (Nat × Nat) :=
  if Layout.Static Mem.layout size align c then some (c, bump) else
  let lo := arenaBase t
  let f := Layout.alignUp (Nat.lcm align Mem.layout.maxAlign) (max bump lo)
  if Layout.Static Mem.layout size align f ∧ f + max size 1 ≤ lo + arenaSize then
    some (f, f + max size 1)
  else none

/-- **The guessing heap's thread part**: a memory whose stack is the thread's and whose contents are
the bytes the running request has in place, not what reads return (reads guess); the liveness the
thread's own actions gave blocks (`ended`); the thread's counters of groups (`grp`) and blocks
(`nblk`); its bump pointer in its arena (`bump`, `gPlace`); and the blocks it hid (`hid`). Nothing
is shared beside the log: the memory's own records are unused, its
operations run on its contents through the thread's reader (`GThread.rd`: the fixed fields from the
block id, the liveness from `ended` and `hid`). The pick is a parameter: the requests depend on
it. -/
structure GThread (pick : Pick) where
  /-- The stack and the contents in place. -/
  mem : Mem
  /-- **The liveness the thread's own actions gave blocks**: freed by its `free` and its end
  (`freeStack`); dead by its frames' pops, its `llvm.stackrestore` and its copies' ends; alive or
  dead by its lifetime markers; dead from the start for its blocks that start dead. A block
  without an entry is alive as far as the thread knows. Every entry records a po-earlier action of
  the thread's, which each model's coherence makes its own log reads see (a block's end byte is
  never written live again after a deallocation, and only the owner marks its allocas' lifetimes
  and ends its frames), so the map adds no UB over the log's. -/
  ended : Std.ExtTreeMap BlockId Live := ∅
  /-- The thread's count of groups: its next access's group is `grpOf` of its code and this
  count (`GThread.nextGrp`). -/
  grp : Nat := 0
  /-- The thread's next block index. -/
  nblk : Nat := 0
  /-- One past the thread's last block placed at its bump pointer (`0`: none yet, the arena's
  start). -/
  bump : Nat := 0
  /-- The thread's count of `nofree` activations: the next one's code (`gEnter`), so the codes of
  one thread's activations differ, as the `nofree` judgement's verdicts need (`VerdictOk`). -/
  nact : Nat := 0
  /-- The thread's open activations, innermost first: a `nofree` one's code, `none` for another
  (`gEnter`, `gExit`). -/
  acts : List (Option Nat) := []
  /-- The windows of the thread's open activations, innermost first, beside `acts`: a rooted
  activation's id once its frame is pushed (`gPush`), `0` for another (`gEnter`, `gExit`;
  `Bind/XThread.lean`). -/
  wins : List Nat := []
  /-- The thread's count of windows of defined functions: the last one's id (`gPush`), so the
  windows of one thread have distinct ids from `1` (`fnWinEntryLoc`, `Bind/LocViol.lean`). -/
  nwin : Nat := 0
  /-- The windows of defined functions of the thread's open activations, innermost first, beside
  `acts`: the window's id once the frame of a defined function's activation is pushed (`gPush`),
  `0` for another activation (`gEnter`, `gExit`). -/
  fwins : List Nat := []
  /-- The blocks the thread hid for a `tail` call (`gHide`): each with the frame depth at the hide
  and whether its end byte was logged hidden (at a callee's frame push, `gPush`). -/
  hid : List (Nat × BlockId × Bool) := []
  /-- The blocks the thread hid for a `tail` call that LLVM reads as not accessing them
  (`BlockMeta.noModRef`; the request `setNoModRef`, `gOwn`): read by the thread's reader alone. -/
  nmr : List BlockId := []

namespace GThread

variable {pick : Pick}

/-- **The thread's reader of block records** (`HeapReg.recsOf`): the null block's record for `0`;
for every other id the fixed fields it encodes (`BlockId.fixed`), the liveness the thread's own
actions gave the block (`ended`, alive without an entry), hidden while the thread hides it (`hid`),
its hide one LLVM exploits as the thread marked it (`nmr`),
never escaped (only the environment step reads `escaped`, and it is `unsupported` here). What other
threads did to a block is read from the log (`gLiveCheck`, `gLiveOf`, `gFree`, `gLifetime`). -/
def rd (g : GThread pick) : Mem.Rd := fun b =>
  if b = 0 then some BlockMeta.null else
  some (BlockMeta.mk (BlockId.fixed b) (g.ended.getD b .alive) (g.hid.any (·.2.1 == b))
    (g.nmr.contains b) false)

/-- The thread part with memory `m`. -/
def withMem (g : GThread pick) (m : Mem) : GThread pick := { g with mem := m }

/-- **The running thread's next group** (`grpNext`): `grpOf` of its code and its count. -/
def nextGrp [Who] (g : GThread pick) : Nat := grpOf (Concurrency.Tid.enc Who.tid) g.grp

/-- Block `b`'s liveness set to `l` by the thread's own action (`ended`). -/
def setLive (g : GThread pick) (b : BlockId) (l : Live) : GThread pick :=
  { g with ended := g.ended.insert b l }

/-- Free every block of a list (`Mem.freeAll`), as the thread's own action: the end of its stack
(`freeStack`). -/
def freeAll (g : GThread pick) (bs : List BlockId) : GThread pick :=
  bs.foldl (fun g b => g.setLive b .freed) g

/-- **End the lifetime of every block of a list**, as the thread's own action: a frame's pop,
`llvm.stackrestore` and a copy's end leave their blocks dead, not freed (`Mem.endAll`). -/
def endAll (g : GThread pick) (bs : List BlockId) : GThread pick :=
  bs.foldl (fun g b => g.setLive b .dead) g

/-- **A fresh block** (`Mem.alloc`) made by the running thread (`Who`): at the address `gPlace`
gives (the drawn answer `c` if it passes `Layout.Static`, else the thread's bump pointer in its
arena; `oom` if neither fits), its id the code of its fixed fields at the thread's next position
(`BlockId.ofFixed`, `blockPos` of the thread's code and its count `nblk`), a block that starts dead
recorded dead (`ended`); `unsupported` when the fields do not fit the code (`Fixed.Fits`: size,
alignment, address space and region index below `2 ^ 64`) or the thread made `blockRadix - 1` blocks already,
so that its next index, which its activation mark encodes, stays below `blockRadix` (`BlockId.since`
then tells no other thread's block as made since a mark of this one). Blocks are not checked for
overlap: a drawn address may overlap another block, which only adds runs (module doc). It reads
the thread's own counters and no other thread's. -/
def alloc [Who] (g : GThread pick) (size align : Nat) (kind : Kind) (live : Live) (c : Nat)
    (unnamed label : Bool := false) (space : AddrSpace := 0) (region : Region := .all)
    (copy : Bool := false) : Except Outcome (Ptr × GThread pick) :=
  match gPlace (Concurrency.Tid.enc Who.tid) g.bump size (max align 1) c with
  | none => .error .oom
  | some (x, bump) =>
    let k : Fixed := { size, align, addr := BitVec.ofNat 64 x, kind, space, region, unnamed, label,
                       copy, startsDead := live == .dead }
    if k.Fits then
      if g.nblk + 1 < blockRadix then
        let t := Concurrency.Tid.enc Who.tid
        let b := BlockId.ofFixed (blockPos t g.nblk) k
        let ended := if live = .dead then g.ended.insert b .dead else g.ended
        .ok (⟨b, 0, []⟩, { g with ended, nblk := g.nblk + 1, bump })
      else .error (.unsupported "a thread's 2^64-th block over the guessing heap (its block id \
        encodes the block's index among the thread's, and its activation mark the next index, both \
        below 2^64)")
    else .error (.unsupported "a block whose size, alignment, address space or region index is \
      2^64 or more over the guessing heap (its block id encodes them, `Fixed.Fits`)")

/-- `Mem.alloca` on the thread part. -/
def alloca [Who] (g : GThread pick) (size align : Nat) (startsDead : Bool) (c : Nat) :
    Except Outcome (Ptr × GThread pick) :=
  match g.mem.frames with
  | [] => .error (.illFormed "alloca outside a function frame")
  | fr :: frs =>
    if Mem.maxAlloc ≤ size then Mem.ub "alloca of 2^63 bytes or more"
    else do
      let (p, g') ← g.alloc size align .stack (if startsDead then .dead else .alive) c
      return (p, g'.withMem { g'.mem with frames := { fr with blks := p.blk :: fr.blks } :: frs })

/-- `Mem.malloc` on the thread part. -/
def malloc [Who] (g : GThread pick) (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) :
    Except Outcome (Ptr × GThread pick) :=
  if !succeed || Mem.maxAlloc ≤ size then .ok (Ptr.null, g)
  else g.alloc size align (.heap fam) .alive c

/-- `Mem.calloc` on the thread part. -/
def calloc [Who] (g : GThread pick) (k n : Nat) (succeed : Bool) (c : Nat) :
    Except Outcome (Ptr × GThread pick) := do
  let size := k * n
  if 2 ^ 64 ≤ size then return (Ptr.null, g)
  let (p, g') ← g.malloc .malloc size 16 succeed c
  if p = Ptr.null then return (p, g')
  return (p, g'.withMem (g'.mem.writeBytes p.blk 0 (List.replicate size (.ofBits 0))))

/-- `Mem.allocCopy` on the thread part: the copy mark is a fixed field, given at allocation. -/
def allocCopy [Who] (g : GThread pick) (size align : Nat) (bs : List Byte) (c : Nat) :
    Except Outcome (Ptr × GThread pick) := do
  let (p, g') ← g.alloc size align .stack .alive c (copy := true)
  return (p, g'.withMem (g'.mem.writeBytes p.blk 0 bs))

/-- `Mem.free` on the thread part. -/
def free (g : GThread pick) (fam : Fam) (p : PPtr) : Except Outcome (GThread pick) :=
  match p with
  | .poison => Mem.ub "free of a poison pointer"
  | .noprov a .. => if a = 0 then .ok g else .error Mem.noprovFree
  | .val q =>
    if q = Ptr.null then .ok g else
    match g.rd q.blk with
    | none => Mem.ub "free of a block that does not exist"
    | some k =>
      if q.off ≠ 0 then Mem.ub "free of a pointer that is not the start of its block"
      else if k.live = .freed then Mem.ub "double free"
      else if k.kind ≠ .heap fam then Mem.ub "free of memory not allocated by this allocator family"
      else .ok (g.setLive q.blk .freed)

/-- `Mem.popFrame` on the thread part. -/
def popFrame (g : GThread pick) : Except Outcome (GThread pick) :=
  match g.mem.frames with
  | [] => .error (.illFormed "return with no frame")
  | fr :: frs => .ok ((g.endAll fr.blks).withMem { g.mem with frames := frs, used := fr.usedAt })

/-- `Mem.stacksave` on the thread part. -/
def stacksave [Who] (g : GThread pick) (c : Nat) : Except Outcome (Ptr × GThread pick) := do
  let (p, g') ← g.alloca 0 1 false c
  match g'.mem.frames with
  | fr :: frs =>
    return (p, g'.withMem
      { g'.mem with frames := { fr with saves := (p.blk, g.mem.used) :: fr.saves } :: frs })
  | [] => .error (.illFormed "stacksave outside a function frame")

/-- `Mem.stackrestore` on the thread part. -/
def stackrestore (g : GThread pick) (tok : PPtr) : Except Outcome (GThread pick) := do
  let t ← match tok with
    | .val t => pure t
    | _ => .error Mem.restoreNotToken
  match g.mem.frames with
  | [] => .error (.illFormed "stackrestore outside a function frame")
  | fr :: frs =>
    match fr.saves.find? (·.1 = t.blk), fr.blks.idxOf? t.blk with
    | some (_, u), some i =>
      return (g.endAll (fr.blks.take i)).withMem { g.mem with
        frames := { fr with blks := fr.blks.drop i,
                            saves := fr.saves.dropWhile (·.1 ≠ t.blk) } :: frs,
        used := u }
    | _, _ => .error Mem.restoreNotLive

/-- `Mem.lifetime` on the thread part, without the vacancy test of `lifetime.start`: whether the
revived block overlaps an alive one is the judgement's, as for an allocation (`gPlace`). On a dead
block outside the innermost frame, one an `llvm.stackrestore` popped, a start is
`Mem.startRestored` and an end leaves the thread part as it is, as at `Mem`. -/
def lifetime (g : GThread pick) (start : Bool) (p : PPtr) : Except Outcome (GThread pick) :=
  match p with
  | .poison => .ok g
  | .noprov _ .. => Mem.ub "lifetime marker on a pointer without provenance"
  | .val q =>
    match g.mem.frames, g.rd q.blk with
    | fr :: _, some k =>
      if q.blk ∈ fr.blks ∧ k.live ≠ .freed then
        if start then
          .ok ((g.setLive q.blk .alive).withMem
            { g.mem with contents := Mem.eraseRange g.mem.contents q.blk 0 k.size })
        else .ok (g.setLive q.blk .dead)
      else if k.live = .dead then
        if start then .error Mem.startRestored else .ok g
      else Mem.ub "lifetime marker on an object that is not a live alloca of this frame"
    | _, _ => Mem.ub "lifetime marker on an object that is not a live alloca of this frame"

end GThread

/-- The memory of a guessing heap's thread part. -/
def GThread.memL (pick : Pick) : Lens (GThread pick) Mem where
  get g := g.mem
  set m g := { g with mem := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- **The guessing heap's thread part shares nothing beside the log**: its shared
part is `Unit`. -/
def GThread.noShL (pick : Pick) : Lens (GThread pick) Unit where
  get _ := ()
  set _ g := g
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

instance instHeapViewGThread (pick : Pick) : HeapView (GThread pick) where
  stackL := (GThread.memL pick).comp Mem.stackL

/-- The exponent of `2` in `n` (`0` for `0`). -/
def GThread.twoExp (n : Nat) : Nat := go n n where
  /-- `m`'s exponent, halving at most `f` times. -/
  go : Nat → Nat → Nat
    | 0, _ => 0
    | f + 1, m => if m != 0 && m % 2 == 0 then go f (m / 2) + 1 else 0

/-- **Activation `a` is the running thread's**, `next` the thread's next activation id: thread
`i`'s ids are `2^(i+1)` times an odd number (`threadActOf`, `IR/Concurrency/Thread.lean`), and in a
module that spawns `next` is one of them as a step begins (`StG.enterThread`), or that one plus one
after the step's one rooted entry (`bindRoots`, `threadActNext`). -/
def GThread.ownAct (next a : Nat) : Bool := GThread.twoExp a == GThread.twoExp (next - next % 2)

/-- **Block `b` is another thread's than the activation with mark `mark`**: not the null block,
and its id's thread is not the mark's (`BlockId.since`'s digits). -/
def GThread.othersBlock (mark : Nat) (b : BlockId) : Bool :=
  b != 0 && BlockId.thread b != mark / blockRadix

/-- The guessing heap's thread part: its records are the thread's reader (`GThread.rd`), its mark
test its own blocks' (`BlockId.since`). It holds the running thread's activations alone: the
activations of the other threads that `arg` roots name it does not see (`HeapReg.unseenActs`; for an
address, every parameter of theirs, whose clause it does not know: `HeapReg.unseenBar`, the ids
that are not odd multiples of the running thread's power of two, as `GThread.ownAct` reads them),
so the step counts them live and the graph of the whole run judges their clauses
(`Bind/XThread.lean`); with `all` (`bindRoots` under `SemCfg.noaliasExact`) its own ended ones too,
so no root is dropped and the graph's `Based` reads every pointer's roots; `LogHeap` asks it only
in a module that spawns, where the threads' ids are apart (`GThread.ownAct`). The age of another thread's block against an activation's mark, which
its ids do not order, it cannot judge, nor whether `memory(...)`'s exemption covers another
thread's stack block (`HeapReg.othersBlock`: the block's thread is not the mark's). Nor whether a
synchronisation object is initialised, which the other threads' calls decide (`HeapReg.syncNote`:
`unknown`, so a mutex or condition-variable call is `unsupported` after its step's UB, a mutex use
before its step: `syncKindLate`). -/
instance instHeapRegGThread (pick : Pick) : HeapReg (GThread pick) where
  recsOf g := g.rd
  recsAll _ := false
  actsAll _ := false
  since _ := BlockId.since
  unseenActs _ next all rs := rs.filterMap fun
    | .arg a _ _ => if a != 0 && (all || !GThread.ownAct next a) then some { id := a } else none
    | _ => none
  unseenBar _ next := [(0, 2 ^ GThread.twoExp (next - next % 2))]
  othersBlock _ := some GThread.othersBlock
  syncNote _ name _ _ _ _ := some (.ok (.unknown s!"{name}: whether the object is initialised is \
    not known on one thread's part of the heap, which does not see the other threads' calls", none))

instance instHeapMemGThread (pick : Pick) : HeapMem (GThread pick) where
  memL := GThread.memL pick

/-- **The heap the wake-up conditions read** over the guessing heap: no block and no byte, so no
word is an integer there (`syncWordAt` is `none`) and every wake-up condition holds (module doc). -/
def wakeHeap : Heap := { blocks := #[], contents := {} }

/-- **The guessing heap's thread part shares nothing beside the log**: a spawned thread
starts with an empty stack, no contents, nothing ended and fresh counters; every wake-up condition
holds (`wakeHeap`); no join in progress is kept (`LShared.joins?`), so a step reads nothing shared
and judges no simultaneous joins (`tprogG_redrawOn`): FVM's pool faults them
(`JoinFail.pending`). -/
instance instLogPartGThread (pick : Pick) : LogPart (GThread pick) where
  Sh := Unit
  shL := GThread.noShL pick
  child _ := { mem := Mem.empty }
  shHeap _ := wakeHeap
  setQueues _ u := u
  joins? _ := none
  setJoins _ u := u
  stack_sh := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The guessing heap**: the logging heap (`LogHeap`) over the thread part `GThread pick`, its
log the operations issued (`BOp`), oldest first. A `def` per pick, so that its shared-heap instance
takes the operations' byte accesses as its events (`instLSharedGMem`). -/
def GMem (pick : Pick) : Type := LogHeap (GThread pick) BOp

/-- The shared part of a guessing heap: the log alone. -/
abbrev GSh := Logged Unit BOp

instance instHeapViewGMem (pick : Pick) : HeapView (GMem pick) :=
  instHeapViewLogHeap (S := GThread pick) (L := BOp)

instance instHeapRegGMem (pick : Pick) : HeapReg (GMem pick) :=
  instHeapRegLogHeap (S := GThread pick) (L := BOp)

/-- The guessing heap's own code (`gAccess`) runs on its thread part's memory. -/
instance instHeapMemGMem (pick : Pick) : HeapMem (GMem pick) :=
  instHeapMemLogHeap (S := GThread pick) (L := BOp)

/-- **The guessing heap's blocks of another thread** (`HeapReg.othersBlock`): its thread part's, in
a module that spawns or not (`GThread.othersBlock`). -/
theorem HeapReg.othersBlock_gmem {pick : Pick} (h : GMem pick) :
    HeapReg.othersBlock h = some GThread.othersBlock := by
  show (if h.ownFrames then HeapReg.othersBlockShared (H := GThread pick) h.mem
    else HeapReg.othersBlock (H := GThread pick) h.mem) = _
  split <;> rfl

/-- **An access to a block that is not a stack block is never in doubt** over the guessing heap
(`StG.exemptUnknown` asks stack blocks only). -/
theorem StG.exemptUnknown_gmem_of_kind {pick : Pick} {s : StG (GMem pick)} {b : BlockId}
    {km : BlockMeta} (hm : s.mem.mem.rd b = some km) (hk : km.kind ≠ .stack) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w : Bool) : s.exemptUnknown b x cands n w = false := by
  have hr : HeapReg.recsOf s.mem b = some km := hm
  simp [StG.exemptUnknown, HeapReg.othersBlock_gmem, hr, hk]

/-- **The guessing heap's own code for a request** (`memAccess`'s, `IR/Sem/Access.lean`) on its
thread part: the content requests on the memory's contents through the thread's reader
(`GThread.rd`; `Mem.loadViaIn`, …), the record requests on the thread part (`GThread.alloc`, …). The
fixed fields are the id's (`fixedOf`). `liveHeap` is `unsupported`: no block list is kept (the
reference configuration has no heap cap, `SemCfg.heapLimit := none`, so it never issues it);
`expose`, `setHidden` and `setFrameHidden` change nothing here (`escaped` is read only by the
environment step, `unsupported` here; a hide is `gHide`'s `hid`); `setNoModRef` marks the block on the
thread part (`GThread.nmr`), which only the thread's reader reads. The activation mark is the
running thread's next position (`blockPos` of its code and its count `nblk`), so that the mark test
(`since`, `BlockId.since`) tells
the thread's blocks made since the mark from all others. A block's region set after its allocation
(`setRegion`, a launched thread's `byval` copy) is `unsupported`: the region is a fixed field,
encoded in the id. -/
def gOwn {pick : Pick} [Who] : {β : Type} → CReq β → GThread pick → Except Outcome (β × GThread pick)
  | _, .load sp t p a ur _ bar _, g =>
    ((g.mem.maskUnread p ur).loadViaUBIn g.rd bar sp t p a).map (·, g)
  | _, .store sp t p v a _ _, g => (g.mem.storeViaIn g.rd sp t p v a).map ((), g.withMem ·)
  | _, .rmw t p a f _ _ _, g => (g.mem.rmwIn g.rd t p a f).map fun (v, m) => (v, g.withMem m)
  | _, .fence _, g => .ok ((), g)
  | _, @CReq.copy move _ d s n _, g =>
    (if move then g.mem.memmoveIn g.rd d s n else g.mem.memcpyIn g.rd d s n).map ((), g.withMem ·)
  | _, .memset d v n _, g => (g.mem.memsetIn g.rd d v n).map ((), g.withMem ·)
  | _, .readCStr .., _ => .error (.unsupported "a C string's read over the guessing heap")
  | _, .byvalBytes p n a ur, g => ((g.mem.maskUnread p ur).byvalBytesIn g.rd p n a).map (·, g)
  | _, .calloc k n ok c, g => g.calloc k n ok c
  | _, .realloc .., _ => .error (.unsupported "realloc over the guessing heap")
  | _, .allocCopy n a bs c, g => g.allocCopy n a bs c
  | _, .lifetime start p, g => (g.lifetime start p).map ((), ·)
  | _, .initGlobal b t v, g => (g.mem.initGlobalIn g.rd b t v).map ((), g.withMem ·)
  | _, .maskCopied d s ur, g => .ok ((), g.withMem (g.mem.maskCopied d s ur))
  | _, .storeBack p _ ur, g => .ok ((), g.withMem (g.mem.maskUnread p ur))
  | _, .poisonAt b size offs, g => .ok ((), g.withMem (offs.foldl (fun mm y =>
      if y < size then mm.writeBytes b y [Byte.poison] else mm) g.mem))
  | _, .poisonRun b o n, g => .ok ((), g.withMem (g.mem.writeBytes b o (Byte.poisons n)))
  | _, .finalize _, _ =>
    .error (.unsupported "the initializes poison writes over the guessing heap")
  | _, .poisonArg .., _ => .error (.unsupported "the dead_on poison writes over the guessing heap")
  | _, .poisonParam .., _ =>
    .error (.unsupported "a parameter's poison writes over the guessing heap")
  | _, .fixedOf b, g => .ok (g.rd.fixed b, g)
  | _, .liveOf b, g => .ok (g.rd.liveness b, g)
  | _, .alloca size align d c, g => g.alloca size align d c
  | _, .malloc fam size align ok c, g => g.malloc fam size align ok c
  | _, .allocGlobal size align ro c u sp r _, g =>
    g.alloc size align (if ro then .const else .global) .alive c u false sp r
  | _, .allocFunc c u l, g => g.alloc 0 1 .func .alive c u l
  | _, .free fam p, g => (g.free fam p).map ((), ·)
  | _, .freeCopy v, g =>
    .ok ((), match v with
      | .ptr (.val p) => g.endAll [p.blk]
      | _ => g)
  | _, .pushFrame cfg f, g => (g.mem.pushFrameB cfg f).map ((), g.withMem ·)
  | _, .popFrame, g => g.popFrame.map ((), ·)
  | _, .freeStack bs, g => .ok ((), g.freeAll bs)
  | _, .stacksave c, g => g.stacksave c
  | _, .stackrestore tok, g => (g.stackrestore tok).map ((), ·)
  | _, .setHidden _ _, g => .ok ((), g)
  | _, .setFrameHidden _, g => .ok ((), g)
  | _, .setNoModRef bs v, g =>
    let rest := g.nmr.filter (!bs.contains ·)
    .ok ((), { g with nmr := if v then bs ++ rest else rest })
  | _, .setRegion .., _ => .error (.unsupported "a block's region set after its allocation over \
      the guessing heap (the region is a fixed field, encoded in the block id)")
  | _, .actMark _, g => .ok (blockPos (Concurrency.Tid.enc Who.tid) g.nblk, g)
  | _, .actExit, g => .ok ((), g)
  | _, .since mark b, g => .ok (BlockId.since mark b, g)
  | _, .liveHeap, _ => .error (.unsupported "the live heap over the guessing heap (no block list \
      is kept: each thread knows only the blocks it ended itself)")
  | _, .expose _, g => .ok ((), g)

section
variable (pick : Pick)

/-- The block records of the running thread's part, as a reader. -/
def gRd : MG (GMem pick) Mem.Rd := do
  return (← get).mem.mem.rd

/-- **Run a function of the thread part**: its answer, or its error thrown, the thread part it
leaves. -/
def liftG {β : Type} (f : GThread pick → Except Outcome (β × GThread pick)) : MG (GMem pick) β := do
  let s ← get
  let r ← liftExcept (f s.mem.mem)
  modify fun s' => s'.setMem { s'.mem with mem := r.2 }
  return r.1

/-- **A request run by the heap's own code** (`gOwn`), logging nothing. -/
def kAccess [Who] {β : Type} (r : CReq β) : MG (GMem pick) β := liftG pick (gOwn r)

/-- **The next group** (`GThread.nextGrp`): `grpOf` of the running thread's code and its own count
(`GThread.grp`), the count moved on. It reads nothing another thread changes, and the accesses of
two threads never share a group (`grpOf_inj`). -/
def grpNext [Who] : MG (GMem pick) Nat := do
  let s ← get
  set (s.setMem { s.mem with mem := { s.mem.mem with grp := s.mem.mem.grp + 1 } })
  return s.mem.mem.nextGrp

/-- **Issue a request**: its choices from the oracle's next internal answer through `pick`, the
operation logged, its answer returned. -/
def issue {β : Type} (q : BReq β) : MG (GMem pick) β := do
  let n ← chooseInt
  let s ← get
  let c := pick q n s.mem.log
  set (s.setMem { s.mem with log := s.mem.log ++ [BOp.of q c] })
  return q.gans c

/-- Issue the request `mk g` in the next group `g`. -/
def issueG [Who] {β : Type} (mk : Nat → BReq β) : MG (GMem pick) β := do
  issue pick (mk (← grpNext pick))

/-- **The location of block `b`'s two liveness bytes**: its lifetime byte
(`recT`), then its end byte (`recE`). -/
def liveLocs (b : BlockId) : AccLoc := { blk := b, off := recBase, size := 2 }

/-- **The liveness a block's two liveness bytes `bs` say**, as an access's check
(`gLiveCheck`) and a record request (`gLiveOf`) read them: freed when the end byte (`bs[1]`) is
neither live nor hidden; else hidden when it is `recHidden` or `recHiddenNMR`, by a hide LLVM
exploits (`Mem.Liveness.noModRef`) when it is `recHiddenNMR`, and dead when the lifetime byte
(`bs[0]`) is not alive. A dead block counts as reused (`Mem.Liveness.reused`, so its read is
`unsupported`, `Mem.reusedRead`): whether an alive block has taken its addresses is decided on the
graph, and a step cannot see the other threads' placements (`deadReadMsg`). -/
def logLiveness (bs : List Byte) : Mem.Liveness :=
  let e := bs.getD 1 Byte.poison
  if e ≠ recLive ∧ e ≠ recHidden ∧ e ≠ recHiddenNMR then ⟨.freed, false, false, false⟩
  else ⟨if bs.getD 0 Byte.poison = recLive then .alive else .dead,
    decide (e = recHidden ∨ e = recHiddenNMR), decide (bs.getD 0 Byte.poison ≠ recLive),
    decide (e = recHiddenNMR)⟩

/-- **The refusal of another thread's read of a frame hidden for a `tail` call** (`gLiveCheck`):
the frame "is torn down before the callee runs" (LangRef c46feed:14193-14194), so for the other
threads its objects are outside their lifetime: a store there is UB (c46feed:3830-3832, raised by
`gLiveCheck`), and a load reads poison, unless the callee's frame has taken the addresses, which a
step cannot see. Where LLVM exploits the hide (`recHiddenNMR`, `Mem.BlockMeta.noModRef`) the read
is UB, as the callee's own is (`Mem.tailAllocaMsg`): BasicAA reads the `tail` call as not accessing
the caller's `alloca`, and the call includes what the threads it starts and joins do, so DSE
deletes the caller's store another thread reads (`corpus/llvm-readings/c72-tail-thread.ll`: exit 42
on its input, the store deleted by `dse`; a native build exits 75 at `-O0`, 238 at `-O2`), the rule's
step 2. Elsewhere the read is `unsupported`, after its own UB. -/
def hiddenOtherMsg : String :=
  "load from another thread's stack frame torn down for a tail call: the callee's frame may \
    reuse its addresses"

/-- **The refusal of a load from a dead block over the guessing heap** (`guessRead`, `gCopy`). A
load from a dead stack object reads poison unless an alive block has taken its addresses, which
makes it `unsupported` (the reuse rule, `Mem.reused`, `Mem.reusedRead`). A step does not see the
placements of the other threads, which the graph checks (`llvmAddrOk`), so it cannot rule a reuse
out, and the read is `unsupported`, after its own UB. -/
def deadReadMsg : String :=
  "load from a dead stack object over the guessing heap: whether an alive block has taken its \
    addresses is decided on the graph, not at the step"

/-- **Whether request `r` checks an access of no byte**: a `load` and a `store` do (`Mem.loadIn`,
`Mem.storeIn`: `Mem.check` at `storeSize` 0, `Mem.checkZero`), so the log's liveness judges a
zero-size one too (`gLiveCheck`); a copy, a `memset` and a `byval` copy of no byte are no-ops that
check nothing (`Mem.memcpyIn`, `Mem.memsetIn`, `Mem.byvalBytesIn`), nor does the log. -/
def zeroChecked {β : Type} : CReq β → Bool
  | .load .. => true
  | .store .. => true
  | _ => false

/-- **The rules of an access of no byte that read the block's liveness `l`** (`Mem.zeroUB`'s
liveness clauses): a freed block, a write (`write`) to a dead block. Another thread's frame a `tail`
call hides is none: an access of no byte reads and writes nothing, so nothing a pass assumes from
the marker can be contradicted by it, and llubi models no `tail` marker; it is defined (the
running thread's own hidden blocks are refused before, by the record check, `Mem.zeroSizeAccess`).
Its other rules (alignment, bounds, read-only memory) read the block's fixed fields, which the
record check judges before the log is read (`recCheck`, `Mem.checkZero`). -/
def zeroLiveRefused (l : Mem.Liveness) (write : Bool) : Bool :=
  decide (l.live = .freed) || (write && decide (l.live = .dead))

/-- **The answer of an access of no byte that `zeroLiveRefused` refuses** (`Mem.zeroRefusal`'s
liveness clauses, in its order): UB in a freed block, else for a write to a dead one (llubi's
reading, `Mem.zeroUB`). -/
def zeroLiveRefusal (l : Mem.Liveness) : Outcome :=
  if l.live = .freed then .ub "use after free"
  else .ub "store to a stack object outside its lifetime"

/-- An access of no byte that `zeroLiveRefused` refuses is one `Mem.zeroRefused` refuses on the same
liveness, whatever the block's fixed fields and the pointer: the clauses are `Mem`'s, read on the
liveness the log gives. -/
theorem zeroRefused_of_zeroLiveRefused {l : Mem.Liveness} {acc : Mem.Access} (k : Fixed)
    (p : Ptr) (h : zeroLiveRefused l (decide (acc = .write)) = true) :
    Mem.zeroRefused k l p acc := by
  simp only [zeroLiveRefused, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Mem.zeroRefused
  rcases h with h | ⟨hw, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hw, Or.inr (Or.inl hd)⟩)

/-- **The record check of an access to `x`, read from the log**: the
liveness bytes of `x`'s block read, plain, in the thread's next group, read as `logLiveness` reads
them. An access to a freed block is UB, and so is a write (`write`) to a block whose lifetime byte
is dead (not alive), hidden or not, or whose end byte is `recHidden`: a frame a `tail` call hides is
torn down for the other threads (LangRef c46feed:14193-14194), so their store there is UB
(c46feed:3830-3832), with `Mem.checkLive`'s message for the callee's. The answer says whether the
block is dead, for a read, which the caller refuses (`deadReadMsg`), and whether another thread
hides it for a `tail` call: its end byte `recHidden` or `recHiddenNMR` while the running thread's
reader does not hide it (`Mem.Rd.hidden`), and whether LLVM exploits that hide (`recHiddenNMR`).
The caller answers such a read UB where LLVM exploits the hide (`Mem.tailAllocaMsg`), else
`unsupported` (`hiddenOtherMsg`), after its other checks, a copy's two operands both checked first
(`gCopy`). A block the running thread hides
is judged by its reader as at `Mem`: the records check before it refuses a load (`Mem.hiddenRead`)
and a store (UB), and a read-modify-write follows `Mem.rmwHidden` (`gRmw`, `Mem.rmwIn`).

An access of no byte (`x.size = 0`) reads no content byte. A copy, a `memset` and a `byval` copy
of none check nothing, so their callers pass `zero` false and the log is not read. A `load` or a
`store` of none (`zero`, `zeroChecked`) meets `Mem.checkZero`'s rules: the record check before it
judges the alignment, the bounds, read-only memory and the thread's own liveness, and here the
liveness the log gives, which holds the other threads' frees and hides: a freed block and a store
to a dead block are UB (`zeroLiveRefused`, `zeroLiveRefusal`, as at `Mem`, `Mem.zeroRefusal`), and
another thread's frame a `tail` call hides is defined (docs: readings of LangRef, "How a reading is
chosen"), and a
load of a dead block answers dead, which the caller refuses (`deadReadMsg`): `Mem.checkZero`
refuses it when an alive block has taken its addresses (`Mem.reusedRead`): a step cannot see it. -/
def gLiveCheck [Who] (x : AccLoc) (write zero : Bool) : MG (GMem pick) (Bool × Bool × Bool) :=
  if x.size = 0 ∧ zero = false then pure (false, false, false) else do
    let bs ← issueG pick (.read .na · (liveLocs x.blk))
    let l := logLiveness bs
    if x.size = 0 then do
      if zeroLiveRefused l write then throw (zeroLiveRefusal l)
      pure (decide (l.live = .dead), false, false)
    else do
      if l.live = .freed then ub "use after free"
      if write ∧ l.live = .dead then ub "store to a stack object outside its lifetime"
      if write ∧ l.hidden then ub "store to a caller's stack during a tail call"
      let rd ← gRd pick
      let other := l.hidden && !rd.hidden x.blk
      return (decide (l.live = .dead), other, other && l.noModRef)

/-- **The less alive of two liveness answers**: freed before dead before alive, hidden or reused if
either is, and so is the hide LLVM exploits (`noModRef`). A check that refuses one refuses their
meet (`Mem.checkLive_meet_error`). -/
def Mem.Liveness.meet (l l' : Mem.Liveness) : Mem.Liveness :=
  ⟨if l.live = .freed ∨ l'.live = .freed then .freed
    else if l.live = .dead ∨ l'.live = .dead then .dead else .alive, l.hidden || l'.hidden,
    l.reused || l'.reused, l.noModRef || l'.noModRef⟩

/-- **A block's liveness, read from the log** (the record request `liveOf`): the thread
part's answer (`gOwn`) met with the one the block's two liveness bytes give, read plain in the
thread's next group (`logLiveness`); the null block's from the thread part alone. So the checks
that read it (`checkR`: the `sret`, `writable` and `dereferenceable` checks; an exception object's
test) see another thread's `free` that the log orders before them, as an access does
(`gLiveCheck`). -/
def gLiveOf [Who] (b : BlockId) : MG (GMem pick) Mem.Liveness := do
  let l ← kAccess pick (.liveOf b)
  if b = 0 then pure l else do
    let bs ← issueG pick (.read .na · (liveLocs b))
    pure (l.meet (logLiveness bs))

/-- `m₁` with the bytes of `x` put back as `m₀` has them. -/
def restoreAt (m₁ m₀ : Mem) (x : AccLoc) : Mem :=
  m₁.writeBytes x.blk x.off (m₀.readBytes x.blk x.off x.size)

/-- **The record check before the guess**: the request run by the heap's own code
on the thread part as it is (`gOwn`), its result and thread part dropped. The errors of the
requests that guess (a load, a `byval` read, a copy) come from the records alone, whatever bytes are
in place (`Mem.loadViaIn_error_of_rd`, `Mem.byvalBytesIn_error_of_rd`, `Mem.copyIn_error_of_rd`),
so a request the records refuse throws here, before it issues anything. -/
def recCheck [Who] {β : Type} (r : CReq β) : MG (GMem pick) Unit :=
  liftG pick fun g => (gOwn r g).map fun _ => ((), g)

/-- **A request that reads `x` and writes nothing**: the record check on the records (`recCheck`)
and on the log (`gLiveCheck`; on another thread's hidden frame UB where LLVM exploits the hide,
`Mem.tailAllocaMsg`, else `unsupported`, `hiddenOtherMsg`, and
on a dead block, `deadReadMsg`; a `load` of no byte as `Mem.checkZero` judges it, `zeroChecked`),
then the bytes guessed, the request run with them in place, the
memory's bytes put back. -/
def guessRead [Who] {β : Type} (r : CReq β) (md : AccMode) (x : AccLoc) : MG (GMem pick) β := do
  recCheck pick r
  let (dead, other, exploited) ← gLiveCheck pick x false (zeroChecked r)
  if exploited then ub Mem.tailAllocaMsg
  if other then unsupported hiddenOtherMsg
  if dead then unsupported deadReadMsg
  let m₀ ← getMem
  let rb ← issueG pick (.read md · x)
  setMem (m₀.writeBytes x.blk x.off (if dead then Byte.poisons x.size else rb))
  let v ← tryCatch (kAccess pick r) fun e => do setMem m₀; throw e
  setMem (restoreAt (← getMem) m₀ x)
  return v

/-- Whether a read-modify-write's result says it wrote: a `cmpxchg`'s success flag, else always. -/
def rmwWrites (res : Val) : Bool :=
  match res with
  | .agg [_, _] => cmpxchgOk res
  | _ => true

/-- **A read-modify-write at `x`**, as `Mem.rmw`: the records check (`Mem.rmwCheckIn`, before the
guess, a hidden block's hide set aside) and the log's, as a read (`gLiveCheck`); then one update
request whose function runs the operation on the memory with the bytes read in place (poison for a
dead block, LangRef c46feed:3830-3832, and for another thread's frame a `tail` call hides, which is
torn down for this thread, c46feed:14193-14194) and gives the bytes it wrote; then the operation's
result, or its error, from the bytes the oracle gave; in another thread's frame hidden by a hide
LLVM exploits, UB unless the update writes there first (`Mem.tailAllocaMsg`, `hiddenOtherMsg`). A failed `cmpxchg` "is equivalent to an
atomic load" (c46feed:12711-12713), so the access is a write only when the update writes: on such a
block an update that writes is UB, as a store is there, and a `cmpxchg` compares poison, which is
`unsupported` (`cmpxchgEq`). On a block the running thread hides, `Mem.rmwIn` answers as
`Mem.rmwHidden`. -/
def gRmw [Who] (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic) (x : AccLoc) :
    MG (GMem pick) Val := do
  let m₀ ← getMem
  let rd ← gRd pick
  let _ ← liftExcept (Mem.rmwCheckIn rd t p a)
  let (dead, other, exploited) ← gLiveCheck pick x false false
  let inPlace : List Byte → Mem := fun rb =>
    m₀.writeBytes x.blk x.off (if dead || other then Byte.poisons x.size else rb)
  let wf : List Byte → Option (List Byte) := fun rb =>
    match (inPlace rb).rmwIn rd t p a f with
    | .ok (res, m₁) => if rmwWrites res then some (m₁.readBytes x.blk x.off x.size) else none
    | .error _ => none
  let rb ← issueG pick (.upd (.atom upd.ord upd.scope) (.atom fail.ord fail.scope) · x wf)
  match (inPlace rb).rmwIn rd t p a f with
  | .ok (res, m₁) =>
    if rmwWrites res ∧ dead then ub "store to a stack object outside its lifetime"
    if rmwWrites res ∧ other then ub "store to a caller's stack during a tail call"
    if exploited then ub Mem.tailAllocaMsg
    if other then unsupported hiddenOtherMsg
    setMem (if rmwWrites res then m₁ else restoreAt m₁ m₀ x)
    return res
  | .error e => if exploited then ub Mem.tailAllocaMsg else throw e

/-- **A copy from `xs` to `xd`**: the record check on the records (`recCheck`) and on the log
(`gLiveCheck`: the source read, then the destination written, UB in another thread's hidden frame;
after both, UB when another thread hides the source by a hide LLVM exploits (`Mem.tailAllocaMsg`),
`unsupported` when it hides it otherwise, `hiddenOtherMsg`, or when the source
is dead, `deadReadMsg`), then the source's bytes guessed, the copy run with them in place, the source's
bytes put back, then the destination's bytes written and logged. -/
def gCopy [Who] (r : CReq Unit) (xs xd : AccLoc) : MG (GMem pick) Unit := do
  recCheck pick r
  let (dead, hs, hx) ← gLiveCheck pick xs false false
  let _ ← gLiveCheck pick xd true false
  if hx then ub Mem.tailAllocaMsg
  if hs then unsupported hiddenOtherMsg
  if dead then unsupported deadReadMsg
  let m₀ ← getMem
  let rb ← issueG pick (.read .na · xs)
  setMem (m₀.writeBytes xs.blk xs.off (if dead then Byte.poisons xs.size else rb))
  tryCatch (kAccess pick r) fun e => do setMem m₀; throw e
  let m₁ ← getMem
  let wb := m₁.readBytes xd.blk xd.off xd.size
  setMem ((restoreAt m₁ m₀ xs).writeBytes xd.blk xd.off wb)
  issueG pick (.write .na · xd wb)

/-- **A request that only writes**: run by the heap's own code, then one write request per access
the logging heap logs for it (`CReq.labelsIn`, the block sizes through the records), with the bytes
written. -/
def gWrite [Who] {β : Type} (r : CReq β) : MG (GMem pick) β := do
  let m₀ ← getMem
  let v ← kAccess pick r
  let m₁ ← getMem
  let rd ← gRd pick
  for l in r.labelsIn rd.size rd.size m₀ v m₁ do
    match l with
    | .wr md x bs => issueG pick (.write md · x bs)
    | _ => pure ()
  return v

/-- **A `writable` argument's store-back** (`CReq.storeBack`; LangRef `writable`: the bytes "will be
(non-atomically) loaded and stored back"), of the `x.size` bytes at `x`: the bytes read through the
oracle, plain (`issueG`, a read request), then the request run with them in place (its masked
offsets made poison, `Mem.maskUnread`), then exactly those bytes written, plain (a write request).
So the store-back stores back what its load returned, not the thread part's own bytes, which hold
only the thread's writes and initialisers; and a racing access of another thread races with the
read or the write, as with LangRef's load and store. The written bytes stay in place, as a write's
do. Its block is checked in the step's check pass (`abiCheck`: a store's record check, which reads
the liveness bytes, `gLiveOf`), so it reads no liveness byte here; a store-back of no byte logs
nothing. -/
def gStoreBack [Who] (r : CReq Unit) (x : AccLoc) : MG (GMem pick) Unit :=
  if x.size = 0 then kAccess pick r else do
    let m₀ ← getMem
    let rb ← issueG pick (.read .na · x)
    setMem (m₀.writeBytes x.blk x.off rb)
    kAccess pick r
    let wb := (← getMem).readBytes x.blk x.off x.size
    issueG pick (.write .na · x wb)

/-- **A content write checked on the log** (`store`, `memset` through a pointer with provenance):
run by the heap's own code (`gOwn`, so a write the records refuse throws before
anything is issued), then the liveness bytes of the block it writes, `x`'s, read as a write's
(`gLiveCheck`: UB if the end byte is gone or hidden, or the lifetime byte dead; for a `store` of no
byte, `unsupported`, `zeroChecked`), then one write request per access the logging heap logs for
it, as `gWrite`. Its liveness read comes before its writes, so a step that makes one such write and
reads before it reads before it writes (the shape rule). The other content writes read no liveness
byte: each is covered by a check in its step's read phase, or its block's liveness never
changes. -/
def gWriteChk [Who] {β : Type} (r : CReq β) (x : AccLoc) : MG (GMem pick) β := do
  let m₀ ← getMem
  let v ← kAccess pick r
  let m₁ ← getMem
  let _ ← gLiveCheck pick x true (zeroChecked r)
  let rd ← gRd pick
  for l in r.labelsIn rd.size rd.size m₀ v m₁ do
    match l with
    | .wr md x bs => issueG pick (.write md · x bs)
    | _ => pure ()
  return v

/-- **The end of an object's lifetime**: run on the records, then logged (and copied) as a plain
write of poison over the whole block, which every access unordered with it races with. -/
def gLifetimeEnd [Who] (r : CReq Unit) (p : PPtr) : MG (GMem pick) Unit := do
  kAccess pick r
  match p with
  | .val q =>
    let m₁ ← getMem
    let rd ← gRd pick
    let x : AccLoc := { blk := q.blk, off := 0, size := rd.size q.blk }
    let bs := List.replicate x.size Byte.poison
    setMem (m₁.writeBytes x.blk 0 bs)
    issueG pick (.write .na · x bs)
  | _ => pure ()

/-! ## The liveness bytes in the log -/

/-- **The location of block `b`'s end byte** (`recE`). -/
def endLoc (b : BlockId) : AccLoc := { blk := b, off := recBase + 1, size := 1 }

/-- **The location of block `b`'s lifetime byte** (`recT`). -/
def lifeLoc (b : BlockId) : AccLoc := { blk := b, off := recBase, size := 1 }

/-- The blocks of the innermost frame of `m`, newest first. -/
def topBlks (m : Mem) : List BlockId := (m.frames.head?.map (·.blks)).getD []

/-- **An allocation's marker**: a no-op fence at mode `.na` naming the block at
offset `0` with size zero (`markerLoc`), the event at which the block's alive interval starts for
the judgements (`llvmLive`); none for the null block. -/
def gMark [Who] (p : Ptr) : MG (GMem pick) Unit :=
  if p.blk = 0 then pure () else issueG pick (.fence .na · (markerLoc p.blk))

/-- **An allocation that writes no byte** (`alloca`, a global's or a function's block,
`stacksave`'s token): run by the heap's own code, then its marker (`gMark`). -/
def gAlloc [Who] (r : CReq Ptr) : MG (GMem pick) Ptr := do
  let p ← kAccess pick r
  gMark pick p
  return p

/-- **A kept global's mark**: a no-op fence at mode `.na` naming the block at offset `15`
(`keptLoc`), for a global the localization refusal exempts (`Module.locKept`), which the claim
reads (`KeptBlk`, `Bind/LocViol.lean`); none for the null block. -/
def gKeptMark [Who] (p : Ptr) : MG (GMem pick) Unit :=
  if p.blk = 0 then pure () else issueG pick (.fence .na · (keptLoc p.blk))

/-- **A kept global's block** (`CReq.allocGlobal` with `kept`): the allocation (`gAlloc`), then
its kept mark (`gKeptMark`). -/
def gAllocKept [Who] (r : CReq Ptr) : MG (GMem pick) Ptr := do
  let p ← gAlloc pick r
  gKeptMark pick p
  return p

/-- **Whether an allocation of block `b` reads the end byte of block `b'`**:
`b'` is a heap block other than `b` whose range overlaps `b`'s, decoded from the ids (`blockClass`,
`blockSpan`). So no draw makes an allocation read the end of a block it does not reuse, which would
synchronise it with a `free` no reference orders before it. -/
def reuses (b' b : BlockId) : Bool :=
  b' != b && blockClass b' == .heap && decide ((blockSpan b').Overlap (blockSpan b))

/-- **A heap allocation's marker**: for a block, the end byte of each heap block it
reuses read with acquire, the allocator synchronisation of C and C++ (C11 7.22.3p2, C++
[new.delete.dataraces]/1: a `free`, whose end write releases, synchronises with the allocation that
reuses its storage); then its marker (`gMark`). The reused blocks are drawn from the oracle, their
number and then each block id, and those it does not reuse are skipped (`reuses`); the heap clause
of `llvmAddrOk`, LLVM's reuse rule (`llvmReuse`: `FVM.SyncObjects.AllocatorSync` over the heap blocks),
judges the list complete. -/
def gHeapMark [Who] (p : Ptr) : MG (GMem pick) Unit :=
  if p.blk = 0 then pure () else do
    let k ← chooseInt
    for _ in List.range k do
      let b ← chooseInt
      if reuses b p.blk then
        let _ ← issueG pick (.read (.atom .acquire .system) · (endLoc b))
    issueG pick (.fence .na · (markerLoc p.blk))

/-- **A heap allocation that writes no byte** (`malloc`): run by the heap's own code, then its
reads of the reused blocks' end bytes and its marker (`gHeapMark`). -/
def gHeapAlloc [Who] (r : CReq Ptr) : MG (GMem pick) Ptr := do
  let p ← kAccess pick r
  gHeapMark pick p
  return p

/-- **A heap allocation that writes its bytes** (`calloc`): run by the heap's own code, then its
reads of the reused blocks' end bytes and its marker (`gHeapMark`), then one write request per
access the logging heap logs for it (`CReq.labelsIn`). -/
def gHeapAllocW [Who] (r : CReq Ptr) : MG (GMem pick) Ptr := do
  let m₀ ← getMem
  let p ← kAccess pick r
  gHeapMark pick p
  let m₁ ← getMem
  let rd ← gRd pick
  for l in r.labelsIn rd.size rd.size m₀ p m₁ do
    match l with
    | .wr md x bs => issueG pick (.write md · x bs)
    | _ => pure ()
  return p

/-- **An allocation that writes its bytes** (a `byval` copy): run by the heap's own code, then its
marker, then one write request per access the logging heap logs for it (`CReq.labelsIn`). -/
def gAllocW [Who] (r : CReq Ptr) : MG (GMem pick) Ptr := do
  let m₀ ← getMem
  let p ← kAccess pick r
  gMark pick p
  let m₁ ← getMem
  let rd ← gRd pick
  for l in r.labelsIn rd.size rd.size m₀ p m₁ do
    match l with
    | .wr md x bs => issueG pick (.write md · x bs)
    | _ => pure ()
  return p

/-- **`free` of a heap block**: run on the records by the heap's own code
(the pointer's checks, the block's kind and family from its id, a double free the thread's own
reader shows, `GThread.ended`),
then, for a block, its end byte read (a double free the log shows: an end byte that is not live is
UB) and written gone, releasing: the allocator synchronisation of C and C++ (a reusing
allocation's read of it acquires). -/
def gFree [Who] (r : CReq Unit) (p : PPtr) : MG (GMem pick) Unit := do
  kAccess pick r
  match p with
  | .val q =>
    if q.blk = 0 then pure () else do
      let bs ← issueG pick (.read .na · (endLoc q.blk))
      if bs.getD 0 Byte.poison ≠ recLive then ub "double free"
      issueG pick (.write (.atom .release .system) · (endLoc q.blk) [Byte.poison])
  | _ => pure ()

/-- **A request that writes end bytes**: run by the heap's own code, then the
end byte of each block `ended` names (from the memory before and after) written `v`, plain: gone
(poison) at a thread's end (`freeStack`, the blocks of its stack, after its pops), which frees
them, so a `nofree` judgement counts it (`freedOf`). -/
def gEnds [Who] {β : Type} (r : CReq β) (v : Byte) (ended : Mem → Mem → List BlockId) :
    MG (GMem pick) β := do
  let m₀ ← getMem
  let a ← kAccess pick r
  let m₁ ← getMem
  for b in ended m₀ m₁ do
    issueG pick (.write .na · (endLoc b) [v])
  return a

/-- **A request that ends lifetimes**: run by the heap's own code, then the
lifetime byte of each block `ended` names (from the memory before and after) written dead (poison),
plain, as `llvm.lifetime.end` writes it: at `llvm.stackrestore` and at a `byval` copy's end. The
end byte stays live, so the block is dead, not freed (`logLiveness`): a load from it reads poison,
a store to it is UB (LangRef c46feed:3830-3832), its address is free for another block
(`llvmAddrOk`: alive needs both bytes on), and no `nofree` judgement counts it as a free
(`freedOf` reads end bytes). -/
def gDead [Who] {β : Type} (r : CReq β) (ended : Mem → Mem → List BlockId) :
    MG (GMem pick) β := do
  let m₀ ← getMem
  let a ← kAccess pick r
  let m₁ ← getMem
  for b in ended m₀ m₁ do
    issueG pick (.write .na · (lifeLoc b) [Byte.poison])
  return a

/-- **Hiding or revealing blocks for a `tail` call**, the blocks `bs` names from the memory before:
kept on the thread part (`GThread.hid`), whose reader marks them hidden (`GThread.rd`), so the
running thread's accesses to them are UB while hidden. The log follows the callee: a hide is kept
pending with the frame depth (`GThread.hid`) and logged, as end writes `recHidden`, when a callee's
frame is pushed (`gPush`), from which on a block the callee makes may take the hidden blocks'
addresses; it is logged revealed, as end writes live, when that callee's frame is popped (`gPop`).
So the reveal itself logs nothing, and a hide that no frame push follows is never logged. Around a
defined callee the log lags the whole memory by one step at each end: the hide is logged at the
callee's push, one machine step after `fnStep` hides the frame, and the reveal at the callee's pop,
one step before `fnResume` reveals it; another thread scheduled in either window reads the frame
live here where `Mem` answers it as hidden, so one run's verdict can miss that access, while the
same access scheduled inside the logged span is judged as at `Mem`; logging each step's hides at its
end (an open item) closes both windows. An intrinsic's `tail` call hides and reveals within its
step, so no other thread runs while its hide is pending. A declaration's `tail` call keeps the frame
hidden while other threads run, and their accesses to it would read as live here, whereas the whole
memory judges them (`Mem.tailAllocaMsg`, a store UB). In a module that spawns, the step that starts
such a call from a frame with stack objects while another thread may run (`tailDeclHides`) is
therefore `unsupported` over this heap, the only one without the whole memory (`tailDeclWhy`,
`IR/Concurrency/Thread.lean`); logging every step's hides at its end is an open item. -/
def gHide [Who] (r : CReq Unit) (h : Bool) (bs : Mem → List BlockId) : MG (GMem pick) Unit := do
  let m₀ ← getMem
  kAccess pick r
  liftG pick fun g => .ok ((), if h then
      { g with hid := (bs m₀).map (fun b => (m₀.frames.length, b, false)) ++ g.hid }
    else { g with hid := g.hid.filter fun e => !(bs m₀).contains e.2.1 })

/-- **The innermost activation's limits** (`StG.acts`), the default ones when there is none. -/
def gTopAct : MG (GMem pick) Act := do
  return ((← get).acts.head?).getD {}

/-- **A frame's push** (`pushFrame`): run by the heap's own code, then the pending hides logged, as
end writes `recHidden`, `recHiddenNMR` for a block whose hide LLVM exploits (`gHide`,
`GThread.nmr`, read through the thread's reader); then, when the innermost activation is rooted (`bindRoots`, which
runs right before the push in `initFn`, gave it an id), its window's entry (`Bind/XThread.lean`):
its id kept on the thread part's stack of windows (`GThread.wins`) for its exit, the entry mark
(`winEntryLoc`), then a parameter mark for each parameter with a clause judged across threads
(`parLoc`: exact `noalias`, `nofree`, `nofreeobj`, and whether the exact `noalias` one is read at
entry by `dereferenceable`). Before the rooted window, the window of the defined function `f` the
request names (`initFn` pushes a frame for each activation of a defined function, and only then):
a fresh id from the thread's count (`GThread.nwin`), kept on the thread part's stack of such
windows (`GThread.fwins`) for its exit, and the entry mark naming the id and `f`
(`fnWinEntryLoc`), which the check of GlobalOpt's localization reads (`Bind/LocViol.lean`). -/
def gPush [Who] (r : CReq Unit) : MG (GMem pick) Unit := do
  kAccess pick r
  let bs ← liftG pick fun g => .ok ((g.hid.filter fun e => !e.2.2).map (·.2.1),
    { g with hid := g.hid.map fun e => (e.1, e.2.1, true) })
  let rd ← gRd pick
  for b in bs do
    issueG pick (.write .na · (endLoc b) [if rd.noModRef b then recHiddenNMR else recHidden])
  match r with
  | .pushFrame _ f =>
    let w ← liftG pick fun g =>
      .ok (g.nwin + 1, { g with nwin := g.nwin + 1, fwins := (g.nwin + 1) :: g.fwins.tail })
    issueG pick (.fence .na · (fnWinEntryLoc w f))
  | _ => pure ()
  let act ← gTopAct pick
  if act.id ≠ 0 then
    liftG pick fun g => .ok ((), { g with wins := act.id :: g.wins.tail })
    issueG pick (.fence .na · (winEntryLoc act.id))
    for sh in act.params do
      let x : XAttrs := ⟨sh.noalias, sh.nofree, sh.nofreeobj, sh.derefRead⟩
      if x.any then issueG pick (.fence .na · (parLoc sh.blk act.id sh.idx x))

/-- **A frame's pop** (`popFrame`, `pthread_exit`'s pops, after the `freeCopy` of the copies the
frame made for its pending call, `freeThreadStack`): run by the heap's own code, then the lifetime
byte of each of the frame's blocks written dead, as `gDead` writes it (a pop frees nothing), then
the blocks hidden by the frame below for this call, logged hidden at its push (`gPush`), logged
revealed, end writes live (`gHide`). -/
def gPop [Who] (r : CReq Unit) : MG (GMem pick) Unit := do
  let m₀ ← getMem
  kAccess pick r
  for b in topBlks m₀ do
    issueG pick (.write .na · (lifeLoc b) [Byte.poison])
  let d := (← getMem).frames.length
  let bs ← liftG pick fun g => .ok ((g.hid.filter fun e => e.1 == d && e.2.2).map (·.2.1),
    { g with hid := g.hid.filter fun e => !(e.1 == d && e.2.2) })
  for b in bs do
    issueG pick (.write .na · (endLoc b) [recLive])

/-- **A lifetime marker** on a block: the records' check (`recCheck`), then the
block's liveness bytes read (a block whose end byte is not live is UB), then the request run, its
contents made poison and logged (`gWrite` for the start, `gLifetimeEnd` for the end), then the
lifetime byte written: alive (`recLive`) at the start, dead (poison) at the end. Through a poison
pointer it is a no-op, through a pointer without provenance UB (the heap's own code). -/
def gLifetime [Who] (r : CReq Unit) (start : Bool) (p : PPtr) : MG (GMem pick) Unit :=
  match p with
  | .val q => do
    recCheck pick r
    let bs ← issueG pick (.read .na · (liveLocs q.blk))
    if bs.getD 1 Byte.poison ≠ recLive then
      ub "lifetime marker on an object that is not a live alloca of this frame"
    if start then gWrite pick r else gLifetimeEnd pick r p
    issueG pick (.write .na · (lifeLoc q.blk) [if start then recLive else Byte.poison])
  | _ => kAccess pick r

/-- **An activation's entry**: its mark, by the heap's own code (`actMark`); for a
`nofree` activation, a fresh code (the thread's count, `GThread.nact`) and the entry fence naming it
(`entryLoc`), a no-op `.na` fence that orders nothing and never races (§1.3); the code, or none for
an activation that is not `nofree`, kept on the thread part's stack of open activations for its
exit (`gExit`), beside a `0` on its stacks of windows (`GThread.wins`, `GThread.fwins`), which its
frame's push names if it has one (`gPush`). -/
def gEnter [Who] (r : CReq Nat) (nofree : Bool) : MG (GMem pick) Nat := do
  let mark ← kAccess pick r
  if nofree then
    let a ← liftG pick fun g =>
      .ok (g.nact,
        { g with nact := g.nact + 1, acts := some g.nact :: g.acts, wins := 0 :: g.wins,
                 fwins := 0 :: g.fwins })
    issueG pick (.fence .na · (entryLoc a))
  else liftG pick fun g =>
    .ok ((), { g with acts := none :: g.acts, wins := 0 :: g.wins, fwins := 0 :: g.fwins })
  return mark

/-- **The innermost activation's exit**: its entry taken off the stack of open
activations, and its window off the stack of windows, a rooted one's exit mark logged
(`winExitLoc`, `Bind/XThread.lean`), then its defined function's window off that stack, its exit
mark logged (`fnWinExitLoc`, `Bind/LocViol.lean`); for a `nofree` one, a verdict drawn from the oracle (odd: violated) and the exit fence
naming its code and the verdict (`exitLoc`), `unsupported` when it says violated: no sentence of
LangRef gives a consequence to breaking a function's `nofree`, and LLVM's reading (UB, docs: threads
and GPU launches, "nofree when a block's age is undecided") needs the block to have existed before
the call, which the judgement below reads in two ways (the registry's `RegEntry.exitWhy` alike). The
`nofree` judgement (`llvmNofreeOk`) keeps the runs whose verdicts are right: violated exactly when a
free of a block allocated before the entry happens before the exit and not before the entry (LangRef
c46feed: 2436-2441, freeing through synchronization included), on the graph or on the graph that
leaves out the synchronisation of the allocations the activation makes (`allocCut`,
`NofreeViolU`). -/
def gExit [Who] : MG (GMem pick) Unit := do
  let top ← liftG pick fun g => .ok (g.acts.head?.join, { g with acts := g.acts.tail })
  let w ← liftG pick fun g => .ok (g.wins.headD 0, { g with wins := g.wins.tail })
  if w ≠ 0 then issueG pick (.fence .na · (winExitLoc w))
  let fw ← liftG pick fun g => .ok (g.fwins.headD 0, { g with fwins := g.fwins.tail })
  if fw ≠ 0 then issueG pick (.fence .na · (fnWinExitLoc fw))
  match top with
  | some a => do
    let n ← chooseInt
    let v := n % 2 == 1
    issueG pick (.fence .na · (exitLoc a v))
    if v then
      unsupported "nofree: a block that existed before the call is freed before its exit (LangRef \
        gives no consequence to breaking a function's nofree)"
  | none => pure ()

/-- **The refusal of `unordered` after the request `k`** (`LogHeap.ordered`): an `unordered` load or
store in a module that spawns is `unsupported` (`CReq.unordered`, `LogHeap.spawns`), with the
logging and poisoning heaps' answer (`CReq.unorderedMsg`), once the request has run, so an access
that is UB on its own (through a poison pointer, out of bounds) is reported as UB. The models give
every atomic access `monotonic`'s per-location coherence (`IR/Concurrency/Label.lean`), which
LangRef says `unordered` lacks (`c46feed:4247-4248`): they would drop the runs where two `unordered`
reads of one location see another thread's writes out of coherence order, and the UB those runs
reach. On one thread there is no other thread's write to see out of order. The guessing heap's
access is its requests under it (`access_gmem`). -/
def gOrdered {β : Type} (r : CReq β) (k : MG (GMem pick) β) : MG (GMem pick) β :=
  k >>= fun v => LogHeap.ordered (S := GThread pick) (L := BOp) r >>= fun _ => pure v

/-- **The guessing heap's content requests** (module doc), before the refusal of `unordered`
(`gOrdered`). -/
def gAccess [Who] : {β : Type} → CReq β → MG (GMem pick) β
  | _, r@(.load _ t p _ _ ao _ _) =>
    match p with
    | .val q => guessRead pick r (.ofAtomic ao) (.of q t)
    | _ => kAccess pick r
  | _, r@(.rmw t p a f upd fail _) =>
    match p with
    | .val q => gRmw pick t p a f upd fail (.of q t)
    | _ => kAccess pick r
  | _, .fence a => issueG pick (.fence (.atom a.ord a.scope) · { blk := 0, off := 0, size := 0 })
  | _, r@(@CReq.copy _ _ d s n _) =>
    match s, d with
    | .val qs, .val qd => gCopy pick r (CReq.locAt qs n) (CReq.locAt qd n)
    | _, _ => kAccess pick r
  | _, r@(.byvalBytes p n _ _) =>
    match p with
    | .val q => guessRead pick r .na (CReq.locAt q n)
    | _ => kAccess pick r
  | _, r@(.lifetime start p) => gLifetime pick r start p
  | _, .readCStr .. => unsupported "a C string's read over the guessing heap"
  | _, .realloc .. => unsupported "realloc over the guessing heap"
  | _, .finalize _ => unsupported "the initializes poison writes over the guessing heap"
  | _, .poisonArg .. => unsupported "the dead_on poison writes over the guessing heap"
  | _, .poisonParam .. => unsupported "a parameter's poison writes over the guessing heap"
  | _, r@(.fixedOf _) => kAccess pick r
  | _, .liveOf b => gLiveOf pick b
  | _, r@(.alloca ..) => gAlloc pick r
  | _, r@(.malloc ..) => gHeapAlloc pick r
  | _, r@(.calloc ..) => gHeapAllocW pick r
  | _, r@(.allocGlobal _ _ _ _ _ _ _ false) => gAlloc pick r
  | _, r@(.allocGlobal _ _ _ _ _ _ _ true) => gAllocKept pick r
  | _, r@(.allocFunc ..) => gAlloc pick r
  | _, r@(.allocCopy ..) => gAllocW pick r
  | _, r@(.free _ p) => gFree pick r p
  | _, r@(.freeCopy v) => gDead pick r fun _ _ =>
    match v with
    | .ptr (.val q) => [q.blk]
    | _ => []
  | _, r@(.pushFrame ..) => gPush pick r
  | _, r@(.popFrame) => gPop pick r
  | _, r@(.freeStack bs) => gEnds pick r Byte.poison fun _ _ => bs
  | _, r@(.stacksave ..) => gAlloc pick r
  | _, r@(.stackrestore ..) => gDead pick r fun m₀ m₁ =>
    (topBlks m₀).take ((topBlks m₀).length - (topBlks m₁).length)
  | _, r@(.setHidden b h) => gHide pick r h fun _ => [b]
  | _, r@(.setFrameHidden h) => gHide pick r h topBlks
  | _, r@(.setNoModRef ..) => kAccess pick r
  | _, r@(.setRegion ..) => kAccess pick r
  | _, r@(.actMark nf) => gEnter pick r nf
  | _, .actExit => gExit pick
  | _, r@(.since ..) => kAccess pick r
  | _, r@(.liveHeap) => kAccess pick r
  | _, r@(.expose _) => kAccess pick r
  | _, r@(.store _ t p _ _ _ _) =>
    match p with
    | .val q => gWriteChk pick r (.of q t)
    | _ => gWrite pick r
  | _, r@(.memset d _ n _) =>
    match d with
    | .val q => gWriteChk pick r (CReq.locAt q n)
    | _ => gWrite pick r
  | _, r@(.initGlobal ..) => gWrite pick r
  | _, r@(.maskCopied ..) => gWrite pick r
  | _, r@(.storeBack p n _) =>
    match p with
    | .val q => gStoreBack pick r (CReq.locAt q n)
    | _ => gWrite pick r
  | _, r@(.poisonAt ..) => gWrite pick r
  | _, r@(.poisonRun ..) => gWrite pick r

end

/-- **The `arg` roots of a pointer**: the activation, the parameter's index, the keep. -/
def PPtr.argRoots : PPtr → List (Nat × Nat × Keep)
  | .val q => q.tags.filterMap fun
    | .arg a i k => some (a, i, k)
    | _ => none
  | _ => []

/-- **The root marks of request `r`** (`Bind/XThread.lean`), from the thread's count of groups
before it (`g₀`) and after it (`g₁`), as the group's count, the activation, the parameter's index
and the keep: each `arg` root of the pointer of an access or a free with each group the request
took (its liveness reads' groups too, which read no content byte; a copy's mask on its destination,
`maskCopied`, through the destination; `realloc`'s read and free of the old block); for a copy,
the source's roots with its read's group (the one before last) and the destination's with its
write's (the last, `gCopy`). The heap's own writes, the poison the semantics writes over
`initializes` and `dead_on_*` bytes (`poisonAt`, `poisonRun`, `finalize`, `poisonArg`,
`poisonParam`), which no clause counts as an access of the program, mark each group they took with
activation `0`, which no activation has (`Policy`, `Bind/XThread.lean`). Over the guessing heap only
`poisonAt` (the post-read poison of `initializes` bytes) and the access arms reach it: `readCStr`,
`realloc`, `poisonRun`, `finalize`, `poisonArg` and `poisonParam` come from steps that are
`unsupported` there (the built-ins that read C strings or reallocate, the environment, the exit's
`initializes` and `dead_on_*` writes); their arms keep the marks right for a heap that runs them.
The other requests carry no pointer an activation's clause reads. -/
def CReq.rootMarks {β : Type} (r : CReq β) (g₀ g₁ : Nat) : List (Nat × Nat × Nat × Keep) :=
  let every (p : PPtr) : List (Nat × Nat × Nat × Keep) :=
    (List.range' g₀ (g₁ - g₀)).flatMap fun n => p.argRoots.map fun (a, i, k) => (n, a, i, k)
  let policy : List (Nat × Nat × Nat × Keep) :=
    (List.range' g₀ (g₁ - g₀)).map fun n => (n, 0, 0, .all)
  match r with
  | .load _ _ p _ _ _ _ _ => every p
  | .store _ _ p _ _ _ _ => every p
  | .rmw _ p _ _ _ _ _ => every p
  | .memset p _ _ _ => every p
  | .readCStr p _ _ => every p
  | .byvalBytes p _ _ _ => every p
  | .realloc p _ _ _ => every p
  | .lifetime _ p => every p
  | .storeBack p _ _ => every p
  | .maskCopied d _ _ => every d
  | .free _ p => every p
  | .poisonAt .. | .poisonRun .. | .finalize _ | .poisonArg .. | .poisonParam .. => policy
  | @CReq.copy _ _ d s _ _ =>
    if g₀ + 2 ≤ g₁ then
      s.argRoots.map (fun (a, i, k) => (g₁ - 2, a, i, k)) ++
        d.argRoots.map fun (a, i, k) => (g₁ - 1, a, i, k)
    else []
  | _ => []

/-- **The running thread's count of groups** (`GThread.grp`), read off its thread part. -/
def gGrp (pick : Pick) : MG (GMem pick) Nat := do
  return (← get).mem.mem.grp

/-- **Root marks** (`rootLoc`): for each group's count, activation, parameter's index and keep, a
no-op `.na` fence naming the root and the running thread's group of that count, in a group of its
own. -/
def gRootMarks (pick : Pick) [Who] (ms : List (Nat × Nat × Nat × Keep)) : MG (GMem pick) Unit := do
  for m in ms do
    issueG pick (.fence .na · (rootLoc m.2.1 m.2.2.1 m.2.2.2 (grpOf (Concurrency.Tid.enc Who.tid) m.1)))

/-- **A request, then its root marks** (`Bind/XThread.lean`): `k` run, then for each root of the
request's pointer and each group the request took (`CReq.rootMarks`), a no-op `.na` fence naming
the root and the group (`rootLoc`), in a group of its own. A request that throws logs no root mark:
its accesses count as based on no parameter, which only adds `noalias` triples to a run that
already faults. A request whose pointer carries no `arg` root logs nothing more. -/
def gRoots (pick : Pick) [Who] {β : Type} (r : CReq β) (k : MG (GMem pick) β) : MG (GMem pick) β := do
  let g₀ ← gGrp pick
  let v ← k
  let g₁ ← gGrp pick
  gRootMarks pick (r.rootMarks g₀ g₁)
  return v

/-- **The guessing heap's requests** (`gAccess`, then its root marks, `gRoots`), before the refusal
of `unordered` (`LogHeap.ordered`); it is not whole: `printf` and the environment step are
`unsupported` over it. -/
instance instLogAccessGThread (pick : Pick) : LogAccess (GThread pick) BOp where
  run w r := @gRoots pick w _ r (@gAccess pick w _ r)
  wholeL := none

/-- **The guessing heap's requests**: `gAccess`, then an `unordered` access refused in a module
that spawns (`LogHeap.ordered`, `instLHeapLogHeap`). -/
instance instLHeapGMem (pick : Pick) : LHeap (GMem pick) :=
  instLHeapLogHeap (S := GThread pick) (L := BOp)

/-- The guessing heap offers no whole memory: the environment step and `printf` are `unsupported`
over it. -/
@[simp] theorem wholeMem_gmem (pick : Pick) : LHeap.wholeMem (GMem pick) = none := rfl

/-- The guessing heap's access: its requests (`gAccess`) and their root marks (`gRoots`), then the
refusal of `unordered` (`gOrdered`). -/
theorem access_gmem (pick : Pick) (w : Who) {β : Type} (r : CReq β) :
    LHeap.access (H := GMem pick) w r = gOrdered pick r (gRoots pick r (gAccess pick r)) := rfl

/-- **The guessing heap is shared**: the log is the threads' (`GSh`), the records each thread's own
(`GThread`), a child starts on its thread part's `child`, every wake-up condition holds
(`wakeHeap`), and a step's events are the accesses of the operations it appended. -/
@[reducible] instance instLSharedGMem (pick : Pick) : LShared (GMem pick) :=
  { instLHeapGMem pick with
    Sh := GSh
    shL := LogHeap.shL (S := GThread pick) (L := BOp)
    child := fun h => { h with mem := LogPart.child (S := GThread pick) h.mem }
    shHeap := fun _ => wakeHeap
    setQueues := fun _ x => x
    joins? := fun _ => none
    setJoins := fun _ x => x
    Ev := BAcc
    ext := fun x x' => (Logged.delta x x').flatMap BOp.accs
    stack_sh := LogHeap.stack_sh (S := GThread pick) (L := BOp) }

/-- **The guessing heap from the empty memory and an empty log**; `spawns` as `LogHeap.spawns`. -/
def GMem.empty (pick : Pick) (spawns : Bool := true) : GMem pick :=
  ({ mem := { mem := Mem.empty }, log := [], spawns } : LogHeap (GThread pick) BOp)

/-- The pool's start over the guessing heap: the main thread alone, about to run `setup`, from the
empty memory and an empty log; `spawns` as `LogHeap.spawns` (pass `Module.spawns`; the default,
yes, answers `unsupported` for every `unordered` load or store, `LogHeap.ordered`). -/
def gThreadsInit (pick : Pick) (setup : MG (GMem pick) CallTarget) (spawns : Bool := true) :
    Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret :=
  let s : StG (GMem pick) := { mem := GMem.empty pick spawns }
  Cfg.init (shLens.get s) s (.init setup)

/-! ## The bridge: the pool's logs are the guessing memory's -/

section
variable {E O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : E → Option O}

/-- A request with choices extends what the guessing memory reaches by its accesses. -/
theorem greaches_req (i : Tid) {β : Type} (q : BReq β) (c : q.Ch) {H : BLog E}
    (h : (llvmBinding sm race obs).GReaches H ()) :
    (llvmBinding sm race obs).GReaches (H ++ tagAccs i (q.accs c)) () := by
  -- the choice is found by unification with the accesses
  refine GReachesOf.req i q ?_ h rfl

/-- **The operations of a log extend what the guessing memory reaches**: each is a request with
choices, which the guessing memory answers. -/
theorem greaches_ops (i : Tid) :
    ∀ (ops : List BOp) {H : BLog E}, (llvmBinding sm race obs).GReaches H () →
      (llvmBinding sm race obs).GReaches (H ++ tagAccs i (ops.flatMap BOp.accs)) ()
  | [], _, h => by simpa [tagAccs] using h
  | o :: ops, H, h => by
    have h1 : (llvmBinding sm race obs).GReaches (H ++ tagAccs i o.accs) () :=
      greaches_req i o.req.2.1 o.req.2.2 h
    have h2 := greaches_ops i ops h1
    simpa [tagAccs, List.append_assoc] using h2

end

/-- **The bridge for LLVM**: every log a pool run of an LLVM module reaches over the guessing heap
is a log the LLVM bindings' guessing memory reaches, whatever `pick`, model, race rule and
observation. The obligations of a lawful binding (`Binding.Lawful`) thus apply to it. -/
theorem tprogG_greaches {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O}
    {race : LlvmRule O} {obs : Event → Option O} (pick : Pick) (cfg : SemCfg) (m : Module)
    {po : POrc} {k₀ k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {L : BLog Event} (h : Reach (tprogG (H := GMem pick) cfg m) po k₀ L k) :
    (llvmBinding sm race obs).GReaches L () := by
  have := (llvmBinding sm race obs).reach_greaches_of_ext (p := tprogG (H := GMem pick) cfg m)
    (fun _ => ()) (fun i _ _ _ hH => greaches_ops i _ hH) h (H₀ := []) .nil
  simpa using this

end LLVM2Lean.IR
