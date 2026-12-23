import LLVM2Lean.IR.Sem.State

/-!
# The requests of the LLVM semantics

(docs: memory model and atomic orderings, "The heaps the semantics runs over")

The places where the semantics reads or writes the **contents** of memory (bytes), and the places
where it reads the **block records** (fixed fields and liveness), named as
requests `CReq β` with an answer of type `β`, and `memAccess`, what each request does on the
concrete memory `Mem`: the code of the place that makes it, copied unchanged.

The machine state is generic in its heap (`StG H`): the whole memory (`Mem`), or a heap that
guesses what a read returns and logs every access for a memory model to judge. The semantics reads
and writes block records and contents through these requests, which each site issues through the
heap (`LHeap.access`, `IR/Sem/HeapClass.lean`). Outside them it sees only the thread's stack
through a lens (`HeapView.stackL`), the block records the access policy reads through an interim
read-only reader (`HeapReg.recsOf`), and the whole memory where a heap offers it (`LHeap.wholeL`;
"Not requests" below). At `Mem` a request is the code of the site that issues it: every equation
below is `rfl`, and each site is at `Mem` a read or write of the memory, up to one reassociation of
`bind` in `Libc.cStr`.

What a request carries is what a heap other than `Mem` needs and the site already knows:
* the access's ordering and scope (`load`, `store`, `rmw`, `fence`), which `Mem` ignores: on one
  thread every ordering reads and writes as the plain access (docs: memory model and atomic
  orderings, "Atomic accesses on one thread");
* the offsets the access policy masks (`ur`: bytes a `memory(write)`/`writeonly` activation reads
  before writing them, and unmarked `initializes` bytes, which read as poison, `checkEffect`); `Mem`
  applies them as a view for the read alone (`Mem.maskUnread`);
* for a read-modify-write, its update as a function of the block records and the value read
  (`Mem.RmwUpd`), with the oracle's choices already made by the site.

**Record requests**. The reads: `fixedOf b`, the fields fixed at
allocation (`Mem.fixedOf`; a heap that encodes them in the block id decodes them from `b`), and
`liveOf b`, the block's liveness (`Mem.livenessOf`; a heap of liveness bytes reads its lifetime and
end bytes), and `liveHeap`, the bytes of the live heap blocks (`Libc.liveHeap`), which the
interpreter's heap cap reads (`Libc.heapFits`) and every heap answers from the memory it holds. The
sites that read records through `fixedOf` and `liveOf`: the pointer readers `PPtr.fixedR`,
`PPtr.addrR`, `PPtr.toIntR`, `PPtr.castR` (`IR/Sem/HeapClass.lean`, `IR/Sem/Operand.lean`),
`ptrIcmp`, `ValMd.applyLeaf`, `ptrPoisonCause`, `blockSize?`, `Eh.excBlock`, `assume align`,
`isspacep`, `memcpy.inline`'s ranges, `realloc`'s old size, `poisonInitializes`, `checkDerefBytes`,
and the record check `checkR` (`Mem.checkRec`): `abiCheck`'s `sret` and `writable` checks and its
`byval` source under a later `readnone`, the interpreter's caps on the memory intrinsics and
`Libc.cArea`. The activation mark is a record read too (`actMark`, the block count at `Mem`;
`pushAct`, `withLimits`), and so is its comparison with a block (`since`: block `b` made at or
after the mark by the memory's count; at `Mem` `mark ≤ b`), whose answer `nofree`'s tests take
(`Act.forbidsFree`, `Act.pendWhy`; read through the interim reader `HeapReg.newer`);
`memory(...)`'s exemption takes the heap's test of the running thread's blocks (`Act.exempt`,
`HeapReg.since`). An integer load's pointer fragments (`Mem.resolveByte`) and a
read-modify-write's update (`Mem.fixedOf`) read the fixed fields through a reader of `fixedOf`'s
shape (`Fixed.resolveByte`, `Recs`), inside the memory operations. The writes: the allocations (`alloca`, `malloc`,
`allocGlobal`, `allocFunc`, `stacksave`, besides the content requests `calloc`, `realloc` and
`allocCopy`, which also write bytes), the ends (`free`, `freeCopy`, `popFrame`, `stackrestore`,
`freeStack`),
the frame push (`pushFrame`), hiding (`setHidden`, `setFrameHidden`, and `setNoModRef`, the hide LLVM
exploits) and the region of a launched
thread's `byval` copy (`setRegion`, `claimCopy`), and the escape mark (`expose`: `ptrtoint`'s
exposure, `exposeR`, and a launch's `externInit` global). At `Mem` each is a memory operation
(`memAccess_*`, `rfl`), and each site is a read or write of the memory (`*_mem`, `*_run`,
`*_fixedP`). Over the guessing heap they run on the thread's reader (`GThread.rd`) through the heap's
own code (`kAccess`, `gOwn`), and also log the liveness events the graph's judgements read
(`gAccess`): the allocations' markers and a heap allocation's reads of the end
bytes of the blocks it reuses, the ends' end writes, a hide's `recHidden` and the activations'
`nofree` fences (their shapes, `CReq.shp`). Over the poisoning heap they run on its memory
(`pAccess`) and log nothing; they touch no block a region check reads (`CReq.blocks`), and the
logging heap logs no access of theirs (`CReq.labels`).

Each request with an operation of the memory instance is that operation at `Mem` (`CReq.toOp`,
`memAccess_toOp`, `IR/Spec/MemModel/ToOp.lean`).

Not requests:
* the stack charges of an `alloca` and of a call's `byval` copies (`Stack.charge`, `allocaStep`,
  `chargeCopies`) and the copies' release (`Stack.uncharge`, `releaseCopies`): they run on the
  thread's stack (`stackWrite`, `HeapView.stackL`), as the stack read of a stack free does
  (`checkStackFree`);
* the access policy's record reads (`accessCheck`, `StG.rootSets`, `StG.noteHeld`): interim, they
  read the block records through the read-only reader `HeapReg.recsOf` (no contents), until the
  policy is revised and they become the policy step's observers;
* `printf`'s format (`Libc.format` takes the whole memory and returns it) and the environment
  step's effects (stage 2b; docs: what LLVM2Lean takes from FVM, "Memory steps outside the layer"):
  they need the whole memory, which a heap offers or not (`LHeap.wholeL`; at `Mem` it does; the
  guessing heap and a launch's heap answer `unsupported`);
* the thread library's wake-up conditions (`syncWordAt`, `IR/Concurrency/ThreadLib.lean`), which read
  the shared heap outside the monad.
-/

namespace LLVM2Lean.IR
open FVM

/-- The live heap: the bytes of the alive heap blocks (the record request `liveHeap`). Linear in
the number of blocks; only the interpreter's `SemCfg.heapLimit` needs it (`Libc.heapFits`). -/
def Libc.liveHeap (mm : Mem) : Nat :=
  mm.blocks.foldl (init := 0) fun n k =>
    match k.kind, k.live with
    | .heap _, .alive => n + k.size
    | _, _ => n

/-- **A request to the heap**: a content request, an access to the bytes of memory the semantics
makes, or a record request, a read or write of the block records (`fixedOf`, `liveOf`, …), with
its answer type `β`. Each constructor names the site(s) that make it; `memAccess` is its meaning
on `Mem`. -/
inductive CReq : Type → Type where
  /-- `load t, p, align a` through the access space `sp` (`Inst.exec`; the exception header's
  fields, `Eh.getField`, at `sp = {}`, alignment 8, plain): the value read, the bytes at the offsets
  `ur` of `p`'s block read as poison. `ao`: the atomic ordering and scope, `none` for a plain load.
  `bar`: the (activation, parameter) pairs whose address a live `captures` keeps private
  (`StG.addrBarSet`), which an integer read of a pointer's bytes may not read (`Mem.loadUB`).
  -/
  | load (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (ur : List Nat) (ao : Option Atomic)
      (bar : List (Nat × Nat) := []) (vol : Bool := false) : CReq Val
  /-- `store t v, p, align a` through `sp` (`Inst.exec`; `Eh.setField` at `sp = {}`, alignment 8).
  `ao` as for `load`. -/
  | store (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) (ao : Option Atomic)
      (vol : Bool := false) : CReq Unit
  /-- A read-modify-write of type `t` at `p`, alignment `a`, update `f` (`cmpxchg`, `atomicrmw`,
  `Inst.exec`): the value `f` answers. `upd` is the ordering and scope when it writes, `fail` when
  it only reads (a failed `cmpxchg`'s failure ordering; both are the instruction's for an
  `atomicrmw`). -/
  | rmw (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
      (vol : Bool := false) : CReq Val
  /-- `fence` with ordering and scope `a` (`Inst.exec`): no access; on `Mem` nothing. -/
  | fence (a : Atomic) : CReq Unit
  /-- A copy of `n` bytes from `s` to `d`: `memmove` when `move` holds, else `memcpy`, whose
  overlapping ranges are UB (the intrinsics, `Intrinsic.exec`, with `move` the test of the
  intrinsic; the built-ins, `Libc.exec`). `move` is a decidable proposition so that the
  intrinsics' site, `if i = .memmove then … else …`, is this request as it stands. -/
  | copy (move : Prop) [Decidable move] (d s : PPtr) (n : Nat) (vol : Bool := false) :
      CReq Unit
  /-- `memset` of `n` bytes at `d` to `v` (`Intrinsic.exec`, `Libc.exec`). -/
  | memset (d : PPtr) (v : PVal 8) (n : Nat) (vol : Bool := false) :
      CReq Unit
  /-- The C string at `p`, at most `max` bytes (`Libc.cStr`): the bytes before the NUL, the bytes
  at the offsets `ur` read as poison (UB on such a byte, `Mem.readCStr`). -/
  | readCStr (p : PPtr) (max : Option Nat) (ur : List Nat) : CReq (List UInt8)
  /-- The `n` bytes a `byval` copy reads at `p`, alignment `a` (`abiCheck`), the bytes at the offsets
  `ur` read as poison. -/
  | byvalBytes (p : PPtr) (n a : Nat) (ur : List Nat) : CReq (List Byte)
  /-- `calloc(k, n)` (`Libc.exec`): a fresh block, zeroed; `ok` and `c` the oracle's answers. -/
  | calloc (k n : Nat) (ok : Bool) (c : Nat) : CReq Ptr
  /-- `realloc(p, n)` (`Libc.exec`): a fresh block receiving the old one's first bytes, the old one
  freed; `ok` and `c` the oracle's answers. -/
  | realloc (p : PPtr) (n : Nat) (ok : Bool) (c : Nat) : CReq Ptr
  /-- A fresh block of `n` bytes, alignment `a`, holding `bs`: a `byval` copy (`makeCopies`); `c` the
  oracle's answer. -/
  | allocCopy (n a : Nat) (bs : List Byte) (c : Nat) : CReq Ptr
  /-- `llvm.lifetime.start` (`start`, which makes the contents poison) or `llvm.lifetime.end`
  (liveness only) on `p` (`Intrinsic.exec`). -/
  | lifetime (start : Bool) (p : PPtr) : CReq Unit
  /-- A global's initialiser `v : t` written over block `b` (`initModule`). -/
  | initGlobal (b : BlockId) (t : Ty) (v : Val) : CReq Unit
  /-- After a copy from `s` to `d`, the destination bytes the source's masked offsets `ur` land on
  made poison (`Mem.maskCopied`; `Intrinsic.exec`, `Libc.exec`'s `memcpy`, `memmove`, `realloc`).
  A request of its own, after the copy: no synchronisation separates the two, so no other thread
  can see the bytes between them without a race. -/
  | maskCopied (d s : PPtr) (ur : List Nat) : CReq Unit
  /-- The store-back of a `writable` argument (`makeCopies`): its `n` bytes at `p` written back as
  they were read, those at the offsets `ur` of `p`'s block poison (`Mem.maskUnread`: the masked
  read, `storeBackRead`). A write of all `n` bytes, so a heap that judges accesses sees it (LangRef
  `writable`: "loaded and stored back"; another thread's unsynchronised access of the range races
  with it); on `Mem` the bytes off the mask are unchanged. -/
  | storeBack (p : PPtr) (n : Nat) (ur : List Nat) : CReq Unit
  /-- The bytes at the offsets `offs` of block `b` below `size` made poison. No read site issues it
  since `poisonInits` writes nothing (the unmarked `initializes` bytes a read reaches are poison in
  its mask only); kept for the heaps that interpret it. -/
  | poisonAt (b : BlockId) (size : Nat) (offs : List Nat) : CReq Unit
  /-- The `n` bytes at offset `o` of block `b` made poison (`poisonInitializes`, an external
  call's `initializes` ranges). -/
  | poisonRun (b : BlockId) (o n : Nat) : CReq Unit
  /-- The `initializes` ranges of the shadow `pr` that no store marked, made poison at a normal
  return (`ParamShadow.finalize`, `finalizeInit`). -/
  | finalize (pr : ParamShadow) : CReq Unit
  /-- What a `dead_on_*` pointer argument `v` leaves dead, made poison (`Mem.poisonArg`, extent
  `n`; `poisonArg`, `argAtExit`). -/
  | poisonArg (n : Option Nat) (v : Val) : CReq Unit
  /-- What a parameter `x` with attributes `a` leaves dead at its function's exit (`unwind`: by
  unwinding), made poison (`ParamAttrs.poisonMem`, `poisonParam`). -/
  | poisonParam (a : ParamAttrs) (unwind : Bool) (x : Option Val) : CReq Unit
  /-- **A record request**: the fixed fields of block `b` (`Mem.fixedOf`; `none` for a block that
  does not exist). A heap that encodes them in the block id answers from `b` alone, logging
  nothing. -/
  | fixedOf (b : BlockId) : CReq (Option Fixed)
  /-- **A record request**: the liveness of block `b` (`Mem.livenessOf`), what a heap of liveness
  bytes reads at `b`'s lifetime and end bytes. -/
  | liveOf (b : BlockId) : CReq Mem.Liveness
  /-- **A record write**: `alloca`'s block (`Mem.alloca`, `allocaStep`): a fresh stack block of
  `size` bytes at alignment `align`, owned by the innermost frame, dead until its `lifetime.start`
  when `startsDead`; `c` the oracle's answer. -/
  | alloca (size align : Nat) (startsDead : Bool) (c : Nat) : CReq Ptr
  /-- **A record write**: a heap block of family `fam` (`Mem.malloc`; `Libc.heapAlloc`,
  `Libc.newAlloc`, `Eh.allocate`), null when `ok` is false or the size is `2^63` or more; `c` the
  oracle's answer. -/
  | malloc (fam : Fam) (size align : Nat) (ok : Bool) (c : Nat) : CReq Ptr
  /-- **A record write**: a global's block (`Mem.allocGlobal`; `initModule`, the launch's
  initialisation), read-only or not, `unnamed` or not, of home space `space` and region `region`
  (a group's copy of a shared global, `allocShared`); `c` the oracle's answer. `kept`: the global
  is exempt from the localization refusal (`Module.locKept`), which only the threads' heaps read
  (`WithReg`, the guessing heap's kept mark); the memory ignores it. -/
  | allocGlobal (size align : Nat) (readOnly : Bool) (c : Nat) (unnamed : Bool) (space : AddrSpace)
      (region : Region) (kept : Bool := false) : CReq Ptr
  /-- **A record write**: a function's or a label's code block (`Mem.allocFunc`; `initModule`, the
  launch's initialisation); `c` the oracle's answer. -/
  | allocFunc (c : Nat) (unnamed label : Bool) : CReq Ptr
  /-- **A record write**: `free` of family `fam` (`Mem.free`; `Libc.freeChecked`, `Eh.release`). -/
  | free (fam : Fam) (p : PPtr) : CReq Unit
  /-- **A record write**: the end of the `byval` copy `v` a call made (`Mem.freeCopy`, `freeCopy`).
  -/
  | freeCopy (v : Val) : CReq Unit
  /-- **A record write**: the frame of function `f` pushed and its stack bytes charged
  (`Mem.pushFrameB`, `initFn`). -/
  | pushFrame (cfg : SemCfg) (f : Nat) : CReq Unit
  /-- **A record write**: the innermost frame popped, its blocks left dead, not freed
  (`Mem.popFrame`, `popFrame`). -/
  | popFrame : CReq Unit
  /-- **A record write**: the end of a thread's stack at `pthread_exit` (`freeThreadStack`, after
  its pops): the blocks `bs`, those of its frames and the `byval` copies of its pending calls,
  freed (`Mem.freeAll`). POSIX ends the storage of a thread's automatic objects with the thread. -/
  | freeStack (bs : List BlockId) : CReq Unit
  /-- **A record write**: `llvm.stacksave`'s token block (`Mem.stacksave`, `Intrinsic.exec`); `c`
  the oracle's answer. -/
  | stacksave (c : Nat) : CReq Ptr
  /-- **A record write**: `llvm.stackrestore tok`, the frame's blocks after `tok` left dead, not
  freed (`Mem.stackrestore`, `Intrinsic.exec`). -/
  | stackrestore (tok : PPtr) : CReq Unit
  /-- **A record write**: block `b` hidden (`h`) or revealed (`Mem.setHidden`; `hideByval`, a
  `byval` copy around a `tail` call). -/
  | setHidden (b : BlockId) (h : Bool) : CReq Unit
  /-- **A record write**: the innermost frame's blocks hidden (`h`) or revealed
  (`Mem.setFrameHidden`, `hideFrame`). -/
  | setFrameHidden (h : Bool) : CReq Unit
  /-- **A record write**: the blocks `bs` marked (`v`) or unmarked as hidden by a `tail` call that LLVM
  reads as not accessing them (`Mem.setNoModRef`, `markNoModRef`). -/
  | setNoModRef (bs : List BlockId) (v : Bool) : CReq Unit
  /-- **A record write**: block `b` given region `r` (`Mem.setRegion`; `claimCopy`, a launched
  thread's `byval` copy). -/
  | setRegion (b : BlockId) (r : Region) : CReq Unit
  /-- **A record read**: the activation mark (`Act.mark`; `pushAct`, `withLimits`), what the
  running thread's blocks are later compared with (`since`); at `Mem` the number of blocks made so
  far (`Mem.blocks.size`). A heap whose ids count each thread's blocks apart puts the thread in the
  mark. It is also the activation's entry: a heap that judges `nofree` on the graph logs the entry
  of an activation that is `nofree` (nothing at `Mem`). -/
  | actMark (nofree : Bool) : CReq Nat
  /-- **The exit of the innermost activation** (`popFrame`, `withLimits`), the entry its `actMark`
  made: a heap that judges `nofree` on the graph logs the exit of a `nofree` activation with a
  verdict drawn from the oracle, `unsupported` when it says violated (`gExit`). Nothing at `Mem`,
  whose frees are judged at the free (`Act.forbidsFree`, and across threads the registry). -/
  | actExit : CReq Unit
  /-- **A record read**: block `b` was made at or after the activation mark `mark` (`actMark`), by
  the memory's count: by any thread where the ids count every thread's blocks, by the mark's thread
  where they count each thread's apart. It is the age test `nofree` takes (`HeapReg.newer`, the same
  answer read without a request; `Act.forbidsFree`); `memory(...)`'s exemption takes the heap's
  test of the running thread's blocks (`HeapReg.since`). At `Mem`, one thread whose block ids count
  its blocks, `mark ≤ b`. -/
  | since (mark : Nat) (b : BlockId) : CReq Bool
  /-- **A record read**: the live heap, the bytes of the alive heap blocks (`Libc.liveHeap`), for
  the interpreter's heap cap (`Libc.heapFits`; never read in the reference semantics). -/
  | liveHeap : CReq Nat
  /-- **A record write**: the escape mark of block `b` (`Mem.escape`): unknown code may access it
  (docs: calls, "Escape: what the environment can reach"). `ptrtoint`'s exposure (`exposeR`,
  `IR/Sem/HeapClass.lean`, after the access policy's note of the held pointer, `StG.noteHeld`) and a
  launch's `externInit` global (`initLaunchModule`). -/
  | expose (b : BlockId) : CReq Unit

/-- **A content request on `Mem`**: the code of the site that makes it, unchanged. The ordering
and scope of an access are not read: on one thread they change nothing (docs: memory model and
atomic orderings, "Atomic accesses on one thread"). It runs on the whole memory a heap holds
(`HeapMem`), so it is the request of every heap that holds one, where the contents are exact (a
sequentially consistent heap, such as the logging one, `IR/Concurrency/LogHeap.lean`); at `Mem` the
lens is the identity. -/
def memAccess {H : Type} [HeapView H] [HeapMem H] {β : Type} : CReq β → MG H β
  | .load sp t p a ur _ bar _ => memRead fun mm => (mm.maskUnread p ur).loadViaUB bar sp t p a
  | .store sp t p v a _ _ => memWrite (·.storeVia sp t p v a)
  | .rmw t p a f _ _ _ => liftMem (·.rmw t p a f)
  | .fence _ => pure ()
  | @CReq.copy move _ d s n _ =>
    if move then memWrite (·.memmove d s n) else memWrite (·.memcpy d s n)
  | .memset d v n _ => memWrite (·.memset d v n)
  | .readCStr p max ur => memRead fun mm => (mm.maskUnread p ur).readCStr p max
  | .byvalBytes p n a ur => memRead fun mm => (mm.maskUnread p ur).byvalBytes p n a
  | .calloc k n ok c => liftMem (·.calloc k n ok c)
  | .realloc p n ok c => liftMem (·.realloc p n ok c)
  | .allocCopy n a bs c => liftMem (·.allocCopy n a bs c)
  | .lifetime start p => memWrite (·.lifetime start p)
  | .initGlobal b t v => memWrite (·.initGlobal b t v)
  | .maskCopied d s ur => memWrite fun mm => .ok (mm.maskCopied d s ur)
  | .storeBack p _ ur => memWrite fun mm => .ok (mm.maskUnread p ur)
  | .poisonAt b size offs => memWrite fun mm => .ok (offs.foldl (fun mm y =>
      if y < size then mm.writeBytes b y [Byte.poison] else mm) mm)
  | .poisonRun b o n => memWrite fun mm => .ok (mm.writeBytes b o (Byte.poisons n))
  | .finalize pr => memWrite fun mm => .ok (pr.finalize mm)
  | .poisonArg n v => memWrite fun mm => .ok (mm.poisonArg n v)
  | .poisonParam a unwind x => memWrite fun mm => .ok (a.poisonMem unwind x mm)
  | .fixedOf b => memRead fun mm => .ok (mm.fixedOf b)
  | .liveOf b => memRead fun mm => .ok (mm.livenessOf b)
  | .alloca size align d c => liftMem (·.alloca size align d c)
  | .malloc fam size align ok c => liftMem (·.malloc fam size align ok c)
  | .allocGlobal size align ro c u sp r _ => liftMem (·.allocGlobal size align ro c u sp r)
  | .allocFunc c u l => liftMem (·.allocFunc c u l)
  | .free fam p => memWrite (·.free fam p)
  | .freeCopy v => memWrite fun mm => .ok (mm.freeCopy v)
  | .pushFrame cfg f => memWrite (·.pushFrameB cfg f)
  | .popFrame => memWrite Mem.popFrame
  | .freeStack bs => memWrite fun mm => .ok (mm.freeAll bs)
  | .stacksave c => liftMem (·.stacksave c)
  | .stackrestore tok => memWrite (·.stackrestore tok)
  | .setHidden b h => memWrite fun mm => .ok (mm.setHidden b h)
  | .setFrameHidden h => memWrite fun mm => .ok (mm.setFrameHidden h)
  | .setNoModRef bs v => memWrite fun mm => .ok (mm.setNoModRef bs v)
  | .setRegion b r => memWrite fun mm => .ok (mm.setRegion b r)
  | .actMark _ => memRead fun mm => .ok mm.blocks.size
  | .actExit => pure ()
  | .since mark b => memRead fun _ => .ok (decide (mark ≤ b))
  | .liveHeap => memRead fun mm => .ok (Libc.liveHeap mm)
  | .expose b => memWrite fun mm => .ok (mm.escape b)

/-! ## The requests on `Mem`, one equation each -/

section
variable {sp : AccSpace} {t : Ty} {p d s : PPtr} {a n k c : Nat} {ur : List Nat} {vol : Bool}

@[simp] theorem memAccess_load (ao : Option Atomic) :
    memAccess (.load sp t p a ur ao [] vol) =
      memRead fun mm => (mm.maskUnread p ur).loadViaU sp t p a :=
  rfl
@[simp] theorem memAccess_loadB (ao : Option Atomic) (bar : List (Nat × Nat)) :
    memAccess (.load sp t p a ur ao bar vol) =
      memRead fun mm => (mm.maskUnread p ur).loadViaUB bar sp t p a := rfl
@[simp] theorem memAccess_store (v : Val) (ao : Option Atomic) :
    memAccess (.store sp t p v a ao vol) = memWrite (·.storeVia sp t p v a) := rfl
@[simp] theorem memAccess_rmw (f : Mem.RmwUpd) (upd fail : Atomic) :
    memAccess (.rmw t p a f upd fail vol) = liftMem (·.rmw t p a f) := rfl
@[simp] theorem memAccess_fence (at_ : Atomic) : memAccess (.fence at_) = pure () := rfl
@[simp] theorem memAccess_copy (move : Prop) [Decidable move] :
    memAccess (.copy move d s n vol) =
      if move then memWrite (·.memmove d s n) else memWrite (·.memcpy d s n) := rfl
@[simp] theorem memAccess_memset (v : PVal 8) :
    memAccess (.memset d v n vol) = memWrite (·.memset d v n) := rfl
@[simp] theorem memAccess_readCStr (max : Option Nat) :
    memAccess (.readCStr p max ur) = memRead fun mm => (mm.maskUnread p ur).readCStr p max := rfl
@[simp] theorem memAccess_byvalBytes :
    memAccess (.byvalBytes p n a ur) = memRead fun mm => (mm.maskUnread p ur).byvalBytes p n a :=
  rfl
@[simp] theorem memAccess_calloc (ok : Bool) :
    memAccess (.calloc k n ok c) = liftMem (·.calloc k n ok c) := rfl
@[simp] theorem memAccess_realloc (ok : Bool) :
    memAccess (.realloc p n ok c) = liftMem (·.realloc p n ok c) := rfl
@[simp] theorem memAccess_allocCopy (bs : List Byte) :
    memAccess (.allocCopy n a bs c) = liftMem (·.allocCopy n a bs c) := rfl
@[simp] theorem memAccess_lifetime (start : Bool) :
    memAccess (.lifetime start p) = memWrite (·.lifetime start p) := rfl
@[simp] theorem memAccess_initGlobal (b : BlockId) (v : Val) :
    memAccess (.initGlobal b t v) = memWrite (·.initGlobal b t v) := rfl
@[simp] theorem memAccess_maskCopied :
    memAccess (.maskCopied d s ur) = memWrite fun mm => .ok (mm.maskCopied d s ur) := rfl
@[simp] theorem memAccess_storeBack :
    memAccess (.storeBack p n ur) = memWrite fun mm => .ok (mm.maskUnread p ur) := rfl
@[simp] theorem memAccess_poisonAt (b : BlockId) (size : Nat) (offs : List Nat) :
    memAccess (.poisonAt b size offs) = memWrite fun mm => .ok (offs.foldl (fun mm y =>
      if y < size then mm.writeBytes b y [Byte.poison] else mm) mm) := rfl
@[simp] theorem memAccess_poisonRun (b : BlockId) (o : Nat) :
    memAccess (.poisonRun b o n) = memWrite fun mm => .ok (mm.writeBytes b o (Byte.poisons n)) :=
  rfl
@[simp] theorem memAccess_finalize (pr : ParamShadow) :
    memAccess (.finalize pr) = memWrite fun mm => .ok (pr.finalize mm) := rfl
@[simp] theorem memAccess_poisonArg (m : Option Nat) (v : Val) :
    memAccess (.poisonArg m v) = memWrite fun mm => .ok (mm.poisonArg m v) := rfl
@[simp] theorem memAccess_poisonParam (pa : ParamAttrs) (unwind : Bool) (x : Option Val) :
    memAccess (.poisonParam pa unwind x) = memWrite fun mm => .ok (pa.poisonMem unwind x mm) := rfl
@[simp] theorem memAccess_fixedOf (b : BlockId) :
    memAccess (.fixedOf b) = memRead fun mm => .ok (mm.fixedOf b) := rfl
@[simp] theorem memAccess_liveOf (b : BlockId) :
    memAccess (.liveOf b) = memRead fun mm => .ok (mm.livenessOf b) := rfl
@[simp] theorem memAccess_alloca (size align : Nat) (d : Bool) (c : Nat) :
    memAccess (.alloca size align d c) = liftMem (·.alloca size align d c) := rfl
@[simp] theorem memAccess_malloc (fam : Fam) (size align : Nat) (ok : Bool) (c : Nat) :
    memAccess (.malloc fam size align ok c) = liftMem (·.malloc fam size align ok c) := rfl
@[simp] theorem memAccess_allocGlobal (size align : Nat) (ro : Bool) (c : Nat) (u : Bool)
    (sp : AddrSpace) (r : Region) (kept : Bool) :
    memAccess (.allocGlobal size align ro c u sp r kept) =
      liftMem (·.allocGlobal size align ro c u sp r) := rfl
@[simp] theorem memAccess_allocFunc (c : Nat) (u l : Bool) :
    memAccess (.allocFunc c u l) = liftMem (·.allocFunc c u l) := rfl
@[simp] theorem memAccess_free (fam : Fam) (p : PPtr) :
    memAccess (.free fam p) = memWrite (·.free fam p) := rfl
@[simp] theorem memAccess_freeCopy (v : Val) :
    memAccess (.freeCopy v) = memWrite fun mm => .ok (mm.freeCopy v) := rfl
@[simp] theorem memAccess_pushFrame (cfg : SemCfg) (f : Nat) :
    memAccess (.pushFrame cfg f) = memWrite (·.pushFrameB cfg f) := rfl
@[simp] theorem memAccess_popFrame : memAccess .popFrame = memWrite Mem.popFrame := rfl
@[simp] theorem memAccess_freeStack (bs : List BlockId) :
    memAccess (.freeStack bs) = memWrite fun mm => .ok (mm.freeAll bs) := rfl
@[simp] theorem memAccess_stacksave (c : Nat) :
    memAccess (.stacksave c) = liftMem (·.stacksave c) := rfl
@[simp] theorem memAccess_stackrestore (tok : PPtr) :
    memAccess (.stackrestore tok) = memWrite (·.stackrestore tok) := rfl
@[simp] theorem memAccess_setHidden (b : BlockId) (h : Bool) :
    memAccess (.setHidden b h) = memWrite fun mm => .ok (mm.setHidden b h) := rfl
@[simp] theorem memAccess_setFrameHidden (h : Bool) :
    memAccess (.setFrameHidden h) = memWrite fun mm => .ok (mm.setFrameHidden h) := rfl
@[simp] theorem memAccess_setNoModRef (bs : List BlockId) (v : Bool) :
    memAccess (.setNoModRef bs v) = memWrite fun mm => .ok (mm.setNoModRef bs v) := rfl
@[simp] theorem memAccess_setRegion (b : BlockId) (r : Region) :
    memAccess (.setRegion b r) = memWrite fun mm => .ok (mm.setRegion b r) := rfl
@[simp] theorem memAccess_actMark (nf : Bool) :
    memAccess (.actMark nf) = memRead fun mm => .ok mm.blocks.size := rfl
@[simp] theorem memAccess_actExit : memAccess .actExit = pure () := rfl
@[simp] theorem memAccess_since (mark : Nat) (b : BlockId) :
    memAccess (.since mark b) = memRead fun _ => .ok (decide (mark ≤ b)) := rfl
@[simp] theorem memAccess_liveHeap :
    memAccess .liveHeap = memRead fun mm => .ok (Libc.liveHeap mm) := rfl
@[simp] theorem memAccess_expose (b : BlockId) :
    memAccess (.expose b) = memWrite fun mm => .ok (mm.escape b) := rfl

end

/-! ## The requests on `Mem` in place (compiled code only)

`memAccess` runs each write on the memory the state still holds (`memWrite`, `liftMem`), so in
compiled code the write copies the block records, whose array a push or an update copies whole
when it is shared. `memAccessFast` runs the writes on the memory taken out of the state
(`memWriteCW`, `liftMemCW`, `memModify`, `IR/Sem/State.lean`): an operation that may fail runs as
its checks on the state's memory, then its write on the memory taken out (`Mem.store_split`, …,
`IR/Memory/Mem.lean`); an update that cannot fail runs on the memory taken out. Every other request
is `memAccess`'s. The writes run in place only when the state holds the only reference to its
memory. The logging and poisoning heaps (`instLogAccessMem.run`, `IR/Concurrency/LogHeap.lean`;
`pLogged`, `pPoisonLoad`, `pPoisonCopy`, `IR/Concurrency/Bind/RuleRun.lean`) keep the memory read
before the request (`m₀ ← getMem`) live across it, so their writes still copy, as with
`memAccess`. `memAccess_eq_fast` installs `memAccessFast` in compiled code (`@[csimp]`); the
kernel, and so `llvm_eval`, `decide` and every proof, keep `memAccess`. -/

/-- **`memAccess` with its writes in place** (compiled code only, `memAccess_eq_fast`): the
allocations (`stacksave` and `realloc` included), the ends (`stackrestore` included), the stores and
the record and poison updates through the split operations; everything else, new requests
included, through `memAccess` itself. -/
def memAccessFast {H : Type} [HeapView H] [HeapMem H] {β : Type} : CReq β → MG H β
  | .store sp t p v a _ _ => memWriteCW (·.storeViaCk sp t p v a) (·.storeW t v)
  | .calloc k n ok c => liftMemCW (·.callocCk k n ok c) (·.callocW k n)
  | .allocCopy n a bs c => liftMemCW (·.allocCopyCk n a c) (·.allocCopyW n a bs)
  | .lifetime start p => memWriteCW (·.lifetimeCk start p) Mem.lifetimeW
  | .maskCopied d s ur => memModify (·.maskCopied d s ur)
  | .storeBack p _ ur => memModify (·.maskUnread p ur)
  | .poisonAt b size offs => memModify fun mm => offs.foldl (fun mm y =>
      if y < size then mm.writeBytes b y [Byte.poison] else mm) mm
  | .poisonRun b o n => memModify (·.writeBytes b o (Byte.poisons n))
  | .finalize pr => memModify pr.finalize
  | .poisonArg n v => memModify (·.poisonArg n v)
  | .poisonParam a unwind x => memModify (a.poisonMem unwind x)
  | .alloca size align d c => liftMemCW (·.allocaCk size align d c) (·.allocaW size align d)
  | .malloc fam size align ok c =>
    liftMemCW (·.mallocCk size align ok c) (·.mallocW fam size align)
  | .allocGlobal size align ro c u sp r _ =>
    liftMemCW (·.allocCk .alive size (max align 1) c)
      (·.allocW size align (if ro then .const else .global) .alive u false sp r false)
  | .allocFunc c u l =>
    liftMemCW (·.allocCk .alive 0 (max 1 1) c) (·.allocW 0 1 .func .alive u l 0 .all false)
  | .free fam p => memWriteCW (·.freeCk fam p) Mem.freeW
  | .freeCopy v => memModify (·.freeCopy v)
  | .popFrame => memWriteCW Mem.popFrameCk Mem.popFrameW
  | .freeStack bs => memModify (·.freeAll bs)
  | .setHidden b h => memModify (·.setHidden b h)
  | .setFrameHidden h => memModify (·.setFrameHidden h)
  | .setNoModRef bs v => memModify (·.setNoModRef bs v)
  | .setRegion b r => memModify (·.setRegion b r)
  | .expose b => memModify (·.escape b)
  | .stacksave c => liftMemCW (·.stacksaveCk c) Mem.stacksaveW
  | .stackrestore tok => memWriteCW (·.stackrestoreCk tok) Mem.stackrestoreW
  | .realloc p n ok c => liftMemCW (·.reallocCk p n ok c) (·.reallocW n)
  | r => memAccess r

/-- **The requests in place are the requests** (`memAccessFast`): each split arm by its
operation's `_split` (`memWrite_split`, `liftMem_split`), each update that cannot fail by
`memWrite_ok`, the rest by definition. Compiled code runs `memAccessFast` wherever it runs
`memAccess`, the heaps' `access` included (`HeapClass.lean`, `LogHeap.lean`); on the logging and
poisoning heaps it gains nothing, since they keep the memory before the request live. -/
@[csimp] theorem memAccess_eq_fast : @memAccess = @memAccessFast := by
  funext H _ _ β r
  cases r with
  | store sp t p v a _ => exact memWrite_split fun m => m.storeVia_split sp t p v a
  | calloc k n ok c =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.calloc_split k n ok c
    exact h
  | allocCopy n a bs c =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.allocCopy_split n a bs c
    exact h
  | lifetime start p => exact memWrite_split fun m => m.lifetime_split start p
  | maskCopied => exact memWrite_ok _
  | storeBack => exact memWrite_ok _
  | poisonAt => exact memWrite_ok _
  | poisonRun => exact memWrite_ok _
  | finalize => exact memWrite_ok _
  | poisonArg => exact memWrite_ok _
  | poisonParam => exact memWrite_ok _
  | alloca size align d c =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.alloca_split size align d c
    exact h
  | malloc fam size align ok c =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.malloc_split fam size align ok c
    exact h
  | allocGlobal size align ro c u sp r _ =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.allocGlobal_split size align ro c u sp r
    exact h
  | allocFunc c u l =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.allocFunc_split c u l
    exact h
  | free fam p => exact memWrite_split fun m => m.free_split fam p
  | freeCopy => exact memWrite_ok _
  | popFrame => exact memWrite_split fun m => m.popFrame_split
  | freeStack => exact memWrite_ok _
  | setHidden => exact memWrite_ok _
  | setFrameHidden => exact memWrite_ok _
  | setNoModRef => exact memWrite_ok _
  | setRegion => exact memWrite_ok _
  | expose => exact memWrite_ok _
  | stacksave c => exact liftMem_split fun m => m.stacksave_split c
  | stackrestore tok => exact memWrite_split fun m => m.stackrestore_split tok
  | realloc p n ok c =>
    have h := liftMem_split (H := H) (α := Ptr) fun m => m.realloc_split p n ok c
    exact h
  | _ => rfl

end LLVM2Lean.IR
