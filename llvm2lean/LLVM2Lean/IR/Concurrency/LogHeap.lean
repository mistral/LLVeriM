import LLVM2Lean.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.WithReg
import LLVM2Lean.IR.Concurrency.Label
import FVM.Libraries.Memory.Races.Hb
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Reach

/-!
# A logging sequentially consistent heap, and the data races of its runs

(docs: what LLVM2Lean takes from FVM, "Data races and DRF-SC"; memory model and atomic orderings,
"The heaps the semantics runs over")

The second instance of the heap class (`LShared`, `IR/Concurrency/Shared.lean`): **the whole memory
with the accesses made to it, in order** (`LogMem`). It holds the whole memory (`HeapMem`,
`LogHeap.stL`), so its requests run as on `Mem` (`memAccess`): the contents are exact, the runs are
sequentially consistent. Each request also appends its accesses to a log, as the labels of the
graph layer (`ILab`, `IR/Concurrency/Label.lean`). The log is part of what the threads share
(`LShared.Sh`), so it is one log, in the pool's order, and a step's new accesses are its memory
events (`LShared.ext`).

**The data races of a run** (`scRaces`): two accesses of different threads to overlapping bytes, at
least one a write, and at least one not atomic across threads (`AccMode.across`) or the two of
different extents (LangRef's race rule, `LangRef c46feed:4138-4146`: two atomic accesses race when
they do not access the exact same bytes), with neither ordered before the other by
happens-before. Happens-before is the clock pass over the run's events (`hbAccs`,
`FVM/Libraries/Memory/Races/Hb.lean`), the race rule's (`ruleAccs`, `Bind/RuleRun.lean`) with no
read poisoned: program order, the pool's spawns and joins, a barrier phase's arrivals (and
synchronising drops) before its leaves, and synchronises-with, a read reading the latest overlapping
write logged before it: from a release write or update, or an atomic write after a release fence, to
an acquire read or update of the same bytes, or to an acquire fence after an atomic read of them, an
update continuing the release sequence of the write it reads (`HbThr`).

**The logging heap is a `LogHeap`**: the Core's logging memory (`Logged`) over a
thread part (`LogPart`: a whole memory here, the memory and the reads to poison for the poisoning
heap, `PThread`), with `spawns` and `ownFrames`. Defined once for every thread part: the stack lens, the refusal of
`unordered` (`LogHeap.ordered`), the shared part (the thread part's and the log, `LogHeap.shL`), a
step's events (`Logged.delta`) and a child's heap (`instLSharedLogHeap`); each heap gives its
requests (`LogAccess`).

What the log leaves out, so what the race judgement misses (an under-approximation of the races):
* `printf`'s format reads and `%n` writes, and the environment step's effects other than an
  external call's `initializes` writes: they act on the memory as a whole (`LHeap.wholeL`), not
  through requests. The `initializes` writes are requests (`poisonInitializes`, `poisonRun`),
  logged as plain writes of the calling thread;
* the end of an object's lifetime.

These omissions weaken only the logging heaps' race verdicts (`--races`, `--race-rule`: samples
of schedules, not proofs): LLVM's safety judgement runs over the guessing heap, where `printf` and
the environment step are `unsupported`. They are runner rows, not claims of the semantics (an
accepted reading; docs: fidelity, "Verdicts of runners and facades").

**The exit writes are logged** as plain writes of the exiting thread: the access policy's poison of
the `initializes` bytes no store marked at a normal return (`finalize`, `LangRef c46feed:1885-1886`)
and the poison of what a `dead_on_*` argument leaves dead (`poisonArg`, `poisonParam`,
`LangRef c46feed:1906-1939`), each of exactly the bytes it makes poison (`CReq.finalizeRuns`,
`CReq.deadRuns`, `CReq.paramDeadRuns` and their laws, `IR/Concurrency/WithReg.lean`). The
`initializes` poison is exactly LangRef's write, and so is a defined function's `dead_on_*`
poison: one `poisonArg` per run of the bytes written through the argument during the call
(`IR.poisonParam`, `ParamShadow.wrote`; `LangRef c46feed:1929-1934`), so a race is reported only on
a byte the callee wrote through it. An environment frame's `dead_on_*` exit poisons the whole extent
(`poisonParam`, one environment the declaration allows). The guessing heap refuses these writes
(`unsupported`, `Bind/Guess.lean`).

A thread's own accesses never race, and a fresh block (`calloc`, a `byval` copy) is reached by no
other thread before its pointer is published, so their logged writes cannot race.

**`unordered` accesses** are `unsupported` in a module that spawns (`LogHeap.spawns`): LangRef gives
them no coherence (`c46feed:4247-4248`), while the models give every atomic access `monotonic`'s
(`IR/Concurrency/Label.lean`), so judging them would drop runs LangRef allows. The refusal comes
after the request has run (`LogHeap.ordered`, `instLHeapLogHeap`): an `unordered` access that is UB
on its own (through a poison pointer, say) is reported as UB, whatever its ordering.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory

/-- A memory event of the logging heap: an access's label, with no payload. -/
abbrev LogEv := ILab Empty

/-! ## A logging heap over a thread part -/

/-- **A logging heap**: the Core's logging memory (`Logged`,
`FVM/Libraries/Concurrency/PoolGraph/Logged.lean`) over the thread's part `S` (a whole memory for
the logging heap; the memory and the reads to poison for the poisoning heap, `PThread`), its log of
`L` entries oldest first, and whether the module spawns. -/
structure LogHeap (S L : Type) extends Logged S L where
  log := []
  /-- The module spawns (`Module.spawns`): an `unordered` access is `unsupported` (module doc).
  `true` unless the caller knows the module runs one thread. -/
  spawns : Bool := true
  /-- The threads share the thread part's blocks and only the stack tells a thread's stack blocks
  apart, so `memory(...)`'s exemption takes the thread part's test for shared blocks
  (`HeapReg.sinceShared`: owned by the running thread's frames, or a `byval` copy of one of its
  pending calls) for the whole run, a call's
  exemption never changing while it runs (`instHeapRegLogHeap`, docs: threads and GPU launches, "A
  call's own allocas across threads"). By default `spawns`. `false` in a GPU launch (`pLaunchInit`):
  its region check already makes another thread's `alloca` or `byval` copy UB to reach
  (`foreignStack`, `claimCopy`), so the block-count test drops no UB there and keeps the thread's
  own copies exempt, as the launch over the whole memory does. -/
  ownFrames : Bool := spawns

/-- **The thread part of a logging heap**: the part of it the threads share (`Sh`, at `shL`,
disjoint from its stack), the part a spawned thread starts with (`child`), and the shared part as
a concrete heap (`shHeap`, what a wake-up condition reads). A logging heap shares this part and
its log (`instLSharedLogHeap`). -/
class LogPart (S : Type) [HeapView S] where
  /-- The part the threads share. -/
  Sh : Type
  /-- Where it sits. -/
  shL : Lens S Sh
  /-- The part a thread spawned from one with part `s` starts with: the shared part, an empty
  stack. -/
  child : S → S
  /-- The shared part as a concrete heap. -/
  shHeap : Sh → Heap
  /-- The condition variables' wait queues replaced in the shared part (`LShared.setQueues`). -/
  setQueues : CondQueues → Sh → Sh
  /-- The joins in progress in the shared part, `none` if it keeps none (`LShared.joins?`). -/
  joins? : Sh → Option (List (List Nat × List Nat))
  /-- The joins in progress replaced in the shared part (`LShared.setJoins`). -/
  setJoins : List (List Nat × List Nat) → Sh → Sh
  /-- **The stack and the shared part are disjoint.** -/
  stack_sh : LensDisjoint (HeapView.stackL (H := S)) shL

/-- **A whole memory as a thread part**: its heap is shared (as `instLSharedMem`'s). -/
instance instLogPartMem : LogPart Mem where
  Sh := Heap
  shL := memHeapL
  child m := m.heap.toMem {}
  shHeap h := h
  setQueues q h := { h with queues := q }
  joins? h := some h.joins
  setJoins j h := { h with joins := j }
  stack_sh := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

namespace LogHeap

variable {S L : Type}

/-- The thread part of a logging heap. -/
def stL : Lens (LogHeap S L) S where
  get h := h.mem
  set m h := { h with mem := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The heap with the entries `l` appended to its log, as `Logged.run` appends. -/
def push (h : LogHeap S L) (l : List L) : LogHeap S L := { h with log := h.log ++ l }

/-- **The shared part of a logging heap**: its thread part's shared part and its log, as the Core's
logging memory over that part, so that a step's events are `Logged.delta`. -/
def shL [HeapView S] [LogPart S] : Lens (LogHeap S L) (Logged (LogPart.Sh S) L) where
  get h := ⟨LogPart.shL.get h.mem, h.log⟩
  set x h := { h with mem := LogPart.shL.set x.mem h.mem, log := x.log }
  get_set x h := by cases x; simp only [Lens.get_set]
  set_get h := by simp only [Lens.set_get]
  set_set x x' h := by simp only [Lens.set_set]

end LogHeap

/-- A logging heap's stack is its thread part's. -/
instance instHeapViewLogHeap {S L : Type} [HeapView S] : HeapView (LogHeap S L) where
  stackL := LogHeap.stL.comp HeapView.stackL

/-- No other thread's activation reaches a logging heap: the hooks' defaults; the policy reads the
thread part's records. In a module that spawns, outside a GPU launch (`LogHeap.ownFrames`), the
threads share the thread part's blocks from the run's start, so the mark test of `memory(...)`'s
exemption is its test for shared blocks (`HeapReg.sinceShared`: at `Mem` and `PThread`, on the
running thread's stack, a frame's block or a pending call's `byval` copy); otherwise, and for `nofree`'s age test, the thread part's. The
activations the step does not see are the thread part's in a module that spawns (the guessing heap's
thread part sees its own thread's alone), none otherwise; the blocks that may be another
thread's are, as the mark test, the thread part's for shared blocks when `ownFrames`. The registry
of initialised synchronisation objects is the thread part's (`HeapReg.syncNote`). -/
instance instHeapRegLogHeap {S L : Type} [HeapReg S] : HeapReg (LogHeap S L) where
  recsOf h := HeapReg.recsOf h.mem
  recsAll h := !h.spawns || HeapReg.recsAll h.mem
  recsList h := HeapReg.recsList h.mem
  oneStack h := !h.spawns && HeapReg.oneStack h.mem
  actsAll h := !h.spawns || HeapReg.actsAll h.mem
  since h := if h.ownFrames then HeapReg.sinceShared h.mem else HeapReg.since h.mem
  sinceShared h := HeapReg.sinceShared h.mem
  newer h := HeapReg.newer h.mem
  unseenActs h next all rs := if h.spawns then HeapReg.unseenActs h.mem next all rs else []
  unseenBar h next := if h.spawns then HeapReg.unseenBar h.mem next else []
  othersBlock h := if h.ownFrames then HeapReg.othersBlockShared h.mem else HeapReg.othersBlock h.mem
  othersBlockShared h := HeapReg.othersBlockShared h.mem
  syncNote h name n k q zero := (HeapReg.syncNote h.mem name n k q zero).map fun r =>
    (fun (seen, m) => (seen, m.map fun m => { h with mem := m })) <$> r

/-- A logging heap holds its thread part's whole memory, if that part holds one. -/
instance instHeapMemLogHeap {S L : Type} [HeapMem S] : HeapMem (LogHeap S L) where
  memL := LogHeap.stL.comp HeapMem.memL

namespace CReq

/-- **An `unordered` load or store** (module doc). -/
def unordered {β : Type} : CReq β → Bool
  | .load _ _ _ _ _ (some a) _ | .store _ _ _ _ _ (some a) => a.ord == .unordered
  | _ => false

/-- The answer to an `unordered` access in a module that spawns (module doc). -/
def unorderedMsg : String :=
  "an unordered atomic access in a module that creates threads (LangRef gives it no coherence, the models do)"

end CReq

/-- **The requests of a logging heap**, before the refusal of `unordered` accesses
(`LogHeap.ordered`), which the heap's `LHeap.access` runs after them: the request run and its
accesses logged (`LogHeap.push`), the whole memory if the heap gives it, and the OS requests
(`LHeap.osReq`), by default the plain ones, which log nothing (`osReqPlain`). -/
class LogAccess (S L : Type) [HeapView S] where
  /-- The request, run and logged. -/
  run : {β : Type} → Who → CReq β → MG (LogHeap S L) β
  /-- The whole memory (`LHeap.wholeL`). -/
  wholeL : Option (Lens (LogHeap S L) Mem)
  /-- An OS request, run and logged (`LHeap.osReq`); by default the plain one, unlogged. -/
  osRun : {β : Type} → Who → OSReq β → MG (LogHeap S L) β := fun _ r => osReqPlain r

namespace LogHeap

variable {S L : Type} [HeapView S]

/-- **The refusal of `unordered`** (module doc): an `unordered` load or store in a module that
spawns is `unsupported`, once it has run without UB (`instLHeapLogHeap`). -/
def ordered {β : Type} (r : CReq β) : MG (LogHeap S L) Unit := do
  if r.unordered && (← get).mem.spawns then unsupported CReq.unorderedMsg

/-- Append the entries `l` to the running thread's log. -/
def appendLog (l : List L) : MG (LogHeap S L) Unit := modify fun s => s.setMem (s.mem.push l)

end LogHeap

/-- **A logging heap's requests**: the request run and logged (`LogAccess.run`), then an `unordered`
one refused in a module that spawns (`LogHeap.ordered`): the refusal applies only to an access that
would otherwise go ahead, so the memory's own UB (a load through poison, say) is reported first. -/
instance instLHeapLogHeap {S L : Type} [HeapReg S] [LogAccess S L] : LHeap (LogHeap S L) where
  access w r := LogAccess.run w r >>= fun v => LogHeap.ordered r >>= fun _ => pure v
  wholeL := LogAccess.wholeL
  osReq w r := LogAccess.osRun w r

/-! ## The frame law of a logging heap

A logging heap's requests write only the heap and the oracle counters (`LHeapFrame`) when its own
requests do (`LogAccessFrame`): the refusal of `unordered` reads the state, appending to the log
writes the heap, and the heap notes no frees. -/

/-- The refusal of `unordered` writes nothing. -/
theorem fixes_logOrdered {S L : Type} [HeapView S] {β : Type} (r : CReq β) :
    Fixes StG.nonHeap (LogHeap.ordered (S := S) (L := L) r) := by
  unfold LogHeap.ordered; fixes_steps

/-- Appending to the log writes the heap only. -/
theorem fixes_appendLog {S L : Type} [HeapView S] (l : List L) :
    Fixes StG.nonHeap (LogHeap.appendLog (S := S) l) := by
  unfold LogHeap.appendLog; fixes_steps

/-- **A logging heap's own requests write only the heap and the oracle counters**
(`LogAccess.run`): what each logging heap proves of its requests. -/
class LogAccessFrame (S L : Type) [HeapView S] [LogAccess S L] : Prop where
  /-- Every request, run and logged, writes only the heap and the counters. -/
  run : ∀ {β : Type} (w : Who) (r : CReq β),
    Fixes StG.nonHeap (LogAccess.run (S := S) (L := L) w r)
  /-- Every OS request writes only the heap, the counters and the OS state; the plain one
  (`osReqPlain`) by default. -/
  osRun : ∀ {β : Type} (w : Who) (r : OSReq β),
      Fixes StG.nonHeapOs (LogAccess.osRun (S := S) (L := L) w r) := by
    intro _ _ r; exact fixes_osReqPlain r

/-- **A logging heap writes only the heap and the oracle counters** when its own requests do
(`LogAccessFrame`). -/
instance instLHeapFrameLogHeap {S L : Type} [HeapReg S] [LogAccess S L] [LogAccessFrame S L] :
    LHeapFrame (LogHeap S L) where
  access w r := by
    show Fixes StG.nonHeap (LogAccess.run (S := S) (L := L) w r >>= fun v =>
      LogHeap.ordered r >>= fun _ => pure v)
    exact Fixes.bind (LogAccessFrame.run w r) fun v =>
      Fixes.bind (fixes_logOrdered r) fun _ => Fixes.pure' v
  freeNote _ := Fixes.pure' _
  osReq w r := LogAccessFrame.osRun w r

/-- **The stack and the shared part of a logging heap are disjoint**, as its thread part's are; the
log is outside the stack. -/
theorem LogHeap.stack_sh {S L : Type} [HeapView S] [LogPart S] :
    LensDisjoint (HeapView.stackL (H := LogHeap S L)) (LogHeap.shL (S := S) (L := L)) where
  get_setT x h := (LogPart.stack_sh (S := S)).get_setT x.mem h.mem
  getT_set m h := by
    show (⟨LogPart.shL.get (HeapView.stackL.set m h.mem), h.log⟩ : Logged _ _) =
      ⟨LogPart.shL.get h.mem, h.log⟩
    rw [(LogPart.stack_sh (S := S)).getT_set m h.mem]

/-- **A logging heap is shared**: its thread part's shared part and its log are the threads', a
child starts on its thread part's `child` with the log as it stands, a wake-up condition reads the
shared heap, and a step's events are the entries it appended (`Logged.delta`). -/
instance instLSharedLogHeap {S L : Type} [HeapReg S] [LogPart S] [LogAccess S L] :
    LShared (LogHeap S L) :=
  { instLHeapLogHeap with
    Sh := Logged (LogPart.Sh S) L
    shL := LogHeap.shL
    child := fun h => { h with mem := LogPart.child h.mem }
    shHeap := fun x => LogPart.shHeap x.mem
    setQueues := fun q x => { x with mem := LogPart.setQueues q x.mem }
    joins? := fun x => LogPart.joins? x.mem
    setJoins := fun j x => { x with mem := LogPart.setJoins j x.mem }
    Ev := L
    ext := Logged.delta
    stack_sh := LogHeap.stack_sh }

/-- **The logging heap**: the whole memory, and the accesses made to it, in order. -/
abbrev LogMem := LogHeap Mem LogEv

/-- The shared part of the logging and the poisoning heaps: the memory's heap and the log. -/
abbrev LogSh := Logged Heap LogEv

namespace CReq

/-- A plain access's location: `n` bytes at `q`. -/
def locAt (q : Ptr) (n : Nat) : AccLoc := { blk := q.blk, off := q.off.toNat, size := n }

/-- A plain read of `n` bytes at `p` in `m`, if `p` has provenance and `n ≠ 0`. -/
def plainRead (m : Mem) (p : PPtr) (n : Nat) : List LogEv :=
  match p with
  | .val q => if n = 0 then [] else [.rd .na (locAt q n) (m.readBytes q.blk q.off.toNat n)]
  | _ => []

/-- **Plain writes of the runs `rs`** (`(block, offset, count)`, an exit write's,
`IR/Concurrency/WithReg.lean`) in `m`, the memory after them; an empty run none. -/
def runWrites (m : Mem) (rs : List (BlockId × Nat × Nat)) : List LogEv :=
  rs.filterMap fun (b, o, n) =>
    if n = 0 then none else some (.wr .na { blk := b, off := o, size := n } (m.readBytes b o n))

/-- A plain write of `n` bytes at `p` in `m` (the memory after it). -/
def plainWrite (m : Mem) (p : PPtr) (n : Nat) : List LogEv :=
  match p with
  | .val q => if n = 0 then [] else [.wr .na (locAt q n) (m.readBytes q.blk q.off.toNat n)]
  | _ => []

/-- **The accesses of request `r`**, run from memory `m₀`, answering `v` and leaving `m₁`: an
access's label as `Inst.label?` gives it (a `cmpxchg` that did not write is a read at its failure
ordering), a library call's plain reads and writes, the poison writes of the access policy byte by
byte, the exit writes as plain writes of their runs (`runWrites`). Not logged: a lifetime's end
(module doc). -/
def labels {β : Type} (r : CReq β) (m₀ : Mem) (v : β) (m₁ : Mem) : List LogEv :=
  match r, v with
  | .load _ t (.val q) _ _ ao _ _, _ =>
    [.rd (.ofAtomic ao) (.of q t) (m₀.readBytes q.blk q.off.toNat t.storeSize)]
  | .store _ t (.val q) _ _ ao _, _ =>
    [.wr (.ofAtomic ao) (.of q t) (m₁.readBytes q.blk q.off.toNat t.storeSize)]
  | .rmw t (.val q) _ _ upd fail _, res =>
    let rb := m₀.readBytes q.blk q.off.toNat t.storeSize
    let wb := m₁.readBytes q.blk q.off.toNat t.storeSize
    match res with
    | .agg [_, _] =>
      if cmpxchgOk res then [.upd (.atom upd.ord upd.scope) (.of q t) rb wb]
      else [.rd (.atom fail.ord fail.scope) (.of q t) rb]
    | _ => [.upd (.atom upd.ord upd.scope) (.of q t) rb wb]
  | .fence a, _ => [.fence (.atom a.ord a.scope)]
  | @CReq.copy _ _ d s n _, _ => plainRead m₀ s n ++ plainWrite m₁ d n
  | .memset d _ n _, _ => plainWrite m₁ d n
  | .readCStr p max _, bs => plainRead m₀ p (Libc.cStrBytes bs.length max)
  | .byvalBytes p n _ _, _ => plainRead m₀ p n
  | .calloc _ _ _ _, q => plainWrite m₁ (.val q) (blockSize m₁ q.blk)
  | .realloc p n _ _, q =>
    if q = Ptr.null then [] else
      plainRead m₀ p (min n (match p with | .val o => blockSize m₀ o.blk | _ => 0)) ++
        plainWrite m₁ (.val q) (blockSize m₁ q.blk)
  | .allocCopy n _ _ _, q => plainWrite m₁ (.val q) n
  | .lifetime true (.val q), _ => plainWrite m₁ (.val { q with off := 0 }) (blockSize m₁ q.blk)
  | .initGlobal b _ _, _ => plainWrite m₁ (.val ⟨b, 0, []⟩) (blockSize m₁ b)
  | .maskCopied (.val d) (.val s) ur, _ =>
    ur.map fun y => .wr .na { blk := d.blk, off := d.off.toNat + (y - s.off.toNat), size := 1 }
      (m₁.readBytes d.blk (d.off.toNat + (y - s.off.toNat)) 1)
  | .storeBack p n _, _ => plainWrite m₁ p n
  | .poisonAt b size offs, _ =>
    (offs.filter (· < size)).map fun y => .wr .na { blk := b, off := y, size := 1 } (m₁.readBytes b y 1)
  | .poisonRun b o n, _ =>
    if n = 0 then [] else [.wr .na { blk := b, off := o, size := n } (m₁.readBytes b o n)]
  | .finalize pr, _ => runWrites m₁ (finalizeRuns m₀ pr)
  | .poisonArg n v, _ => runWrites m₁ (deadRuns m₀ n v)
  | .poisonParam a unwind x, _ => runWrites m₁ (paramDeadRuns m₀ a unwind x)
  | _, _ => []

/-- **`labels` with the block sizes read through `sz₀` (before) and `sz₁` (after)**, for a heap whose
memory does not hold the records (the guessing heap, `gWrite`); `labels` is it at the memory's
sizes (`labels_eq_labelsIn`). The exit writes read their blocks' records on `m₀`: the guessing
heap refuses them. -/
def labelsIn {β : Type} (sz₀ sz₁ : BlockId → Nat) (r : CReq β) (m₀ : Mem) (v : β) (m₁ : Mem) :
    List LogEv :=
  match r, v with
  | .load _ t (.val q) _ _ ao _ _, _ =>
    [.rd (.ofAtomic ao) (.of q t) (m₀.readBytes q.blk q.off.toNat t.storeSize)]
  | .store _ t (.val q) _ _ ao _, _ =>
    [.wr (.ofAtomic ao) (.of q t) (m₁.readBytes q.blk q.off.toNat t.storeSize)]
  | .rmw t (.val q) _ _ upd fail _, res =>
    let rb := m₀.readBytes q.blk q.off.toNat t.storeSize
    let wb := m₁.readBytes q.blk q.off.toNat t.storeSize
    match res with
    | .agg [_, _] =>
      if cmpxchgOk res then [.upd (.atom upd.ord upd.scope) (.of q t) rb wb]
      else [.rd (.atom fail.ord fail.scope) (.of q t) rb]
    | _ => [.upd (.atom upd.ord upd.scope) (.of q t) rb wb]
  | .fence a, _ => [.fence (.atom a.ord a.scope)]
  | @CReq.copy _ _ d s n _, _ => plainRead m₀ s n ++ plainWrite m₁ d n
  | .memset d _ n _, _ => plainWrite m₁ d n
  | .readCStr p max _, bs => plainRead m₀ p (Libc.cStrBytes bs.length max)
  | .byvalBytes p n _ _, _ => plainRead m₀ p n
  | .calloc _ _ _ _, q => plainWrite m₁ (.val q) (sz₁ q.blk)
  | .realloc p n _ _, q =>
    if q = Ptr.null then [] else
      plainRead m₀ p (min n (match p with | .val o => sz₀ o.blk | _ => 0)) ++
        plainWrite m₁ (.val q) (sz₁ q.blk)
  | .allocCopy n _ _ _, q => plainWrite m₁ (.val q) n
  | .lifetime true (.val q), _ => plainWrite m₁ (.val { q with off := 0 }) (sz₁ q.blk)
  | .initGlobal b _ _, _ => plainWrite m₁ (.val ⟨b, 0, []⟩) (sz₁ b)
  | .maskCopied (.val d) (.val s) ur, _ =>
    ur.map fun y => .wr .na { blk := d.blk, off := d.off.toNat + (y - s.off.toNat), size := 1 }
      (m₁.readBytes d.blk (d.off.toNat + (y - s.off.toNat)) 1)
  | .storeBack p n _, _ => plainWrite m₁ p n
  | .poisonAt b size offs, _ =>
    (offs.filter (· < size)).map fun y => .wr .na { blk := b, off := y, size := 1 } (m₁.readBytes b y 1)
  | .poisonRun b o n, _ =>
    if n = 0 then [] else [.wr .na { blk := b, off := o, size := n } (m₁.readBytes b o n)]
  | .finalize pr, _ => runWrites m₁ (finalizeRuns m₀ pr)
  | .poisonArg n v, _ => runWrites m₁ (deadRuns m₀ n v)
  | .poisonParam a unwind x, _ => runWrites m₁ (paramDeadRuns m₀ a unwind x)
  | _, _ => []

theorem labels_eq_labelsIn {β : Type} (r : CReq β) (m₀ : Mem) (v : β) (m₁ : Mem) :
    r.labels m₀ v m₁ = r.labelsIn (blockSize m₀) (blockSize m₁) m₀ v m₁ := by
  unfold labels labelsIn; rfl

end CReq

/-- **The logging heap's requests**: the memory's (`memAccess`, on the memory it holds), then the
request's accesses appended to the log (the refusal of an `unordered` one in a module that spawns
is `LogHeap.ordered`, after). Its environment step and `printf` run on the whole memory
(`LHeap.wholeL`), unlogged, except an external call's `initializes` writes, which are requests
(module doc); the exit writes are requests too, logged (`runWrites`). -/
instance instLogAccessMem : LogAccess Mem LogEv where
  run _ r := do
    let m₀ ← getMem
    let v ← memAccess r
    let m₁ ← getMem
    LogHeap.appendLog (r.labels m₀ v m₁)
    return v
  wholeL := some LogHeap.stL

/-- **The logging heap's own requests write only the heap and the oracle counters**: the
memory's request, then its accesses appended to the log. -/
instance : LogAccessFrame Mem LogEv where
  run _ r := by
    show Fixes StG.nonHeap (LogAccess.run (self := instLogAccessMem) _ r)
    delta instLogAccessMem; dsimp only [LogAccess.run]
    refine Fixes.bind (by unfold getMem; fixes_steps) fun _ => ?_
    refine Fixes.bind (fixes_memAccess r) fun _ => ?_
    refine Fixes.bind (by unfold getMem; fixes_steps) fun _ => ?_
    exact Fixes.bind (fixes_appendLog _) fun _ => Fixes.pure' _

/-- The pool's start over the logging heap: the main thread alone, about to run `setup`, from the
empty memory and an empty log; `spawns` as `LogHeap.spawns` (pass `Module.spawns`). -/
def logThreadsInit (setup : MG LogMem CallTarget) (spawns : Bool := true) :
    Cfg (StG LogMem) LogSh Event (TCtlG LogMem) Ret :=
  let s : StG LogMem := { mem := { mem := Mem.empty, spawns } }
  Cfg.init (shLens.get s) s (.init setup)

/-! ## Happens-before and the races of a run -/

/-- **The logging heap's locations for happens-before** (`HbCfg`,
`FVM/Libraries/Memory/Races/Hb.lean`): two locations overlap when they share a byte; only accesses
of the exact same bytes synchronise (a release write synchronises with a *perfectly overlapping*
acquire, through perfectly overlapping read-modify-writes, LangRef `c46feed:4202-4206`,
`:4260-4266`) or are exempt from racing as two atomics (`:4138-4146`); barrier phases order. -/
def logHb : HbCfg AccLoc where
  ov x y := x.overlaps y
  same x y := x == y

/-- A logged access with its thread and clock (`HbRec`). -/
abbrev LogAcc := HbRec AccMode AccLoc (List Byte) Empty

/-- **The data races of a sequentially consistent run**, as (earlier, later) pairs of accesses: the
clock pass (`hbAccs`, `hbPairs`) at the logging heap's locations, no read poisoned. -/
def scRaces (l : List (Ev Event LogEv)) : List (LogAcc × LogAcc) :=
  hbPairs logHb (hbAccs logHb (fun _ _ => false) l)

/-! ## The logging heap with the registry

(docs: threads and GPU launches, "Activations across threads") -/

/-- **The pool's start over the logging heap with the registry** (`WithReg`, `tprogR`): the main
thread alone, about to run `setup`, from the empty memory, an empty log and the empty registry;
`spawns` as `LogHeap.spawns` and, for both heaps, as `ownFrames`. A run from it logs the accesses as `logThreadsInit`'s does and judges
the activations' limits across threads, in happens-before, as `threadsInitR`'s does: the race
judgement (`scRaces`) reads its events, the registry its own clocks. -/
def logThreadsInitR (setup : MG (WithReg Tid LogMem) CallTarget) (spawns : Bool := true) :
    Cfg (StG (WithReg Tid LogMem)) (LShared.Sh (WithReg Tid LogMem)) Event
      (TCtlG (WithReg Tid LogMem)) Ret :=
  let s : StG (WithReg Tid LogMem) :=
    { mem := { base := { mem := Mem.empty, spawns }, self := .root, ownFrames := spawns } }
  Cfg.init (shLens.get s) s (.init setup)

end LLVM2Lean.IR
