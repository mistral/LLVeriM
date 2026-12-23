import LLVM2Lean.IR.Concurrency.Shared
import LLVM2Lean.IR.Concurrency.Registry
import LLVM2Lean.IR.Sem.Libc
import LLVM2Lean.IR.Sem.Step
import LLVM2Lean.IR.Concurrency.Label

/-!
# A heap with the registry of live rooted activations

(docs: threads and GPU launches, "Activations across threads")

`WithReg I H`: the heap `H`, the registry of the threads' live rooted activations (`Reg I`,
`IR/Concurrency/Registry.lean`) and the running thread's id (`self`, of type `I`). The registry is
in the part the threads share (`LShared.Sh (WithReg I H) = LShared.Sh H × Reg I`); `self` stays with
the thread.

Its hooks (`HeapReg.liveActs`, `quiet`, `foreignAccess`, `foreignFree`) are the registry's
operations for thread `self`, after `H`'s own:
* the live activations are the thread's and the other threads' entries (`Reg.others`), so that a
  `captures` root of another thread's live call is live (`rootsForbid`, `StG.revokedIn`);
* an access is judged by the other threads' `noalias` shadows, which it updates
  (`Reg.foreignAccess`);
* a free by their `nofreeobj` and exact `noalias` (`Reg.foreignFree`) and parameter `nofree`;
* in a module that spawns (`ownFrames`, set from the run's start) the mark test of `memory(...)`'s
  exemption asks that the running thread's stack hold the block (`HeapReg.sinceShared`: a frame's
  block or a pending call's `byval` copy): another
  thread's `alloca` made during a call is not the call's (docs: threads and GPU launches, "A call's
  own allocas across threads");
* the fast paths may skip both when no other thread's entry has a parameter shadow (`Reg.quiet`)
  and no ended call still binds them (`Reg.gone`);
* under the registry's clocks (`Reg.hb`, from the run's first spawn) the running thread's part of
  them is its own (`hbl`, which a spawned thread copies), its accesses are noted (`CReq.hbOps`,
  `noteOp`: synchronisation, and the accesses later entries judge), and so are its frees and its
  environment steps (`HeapReg.freeNote`, `HeapReg.envNote`), with an ended call judging what its
  exit does not happen before (`Reg.goneAccess`, `Reg.goneFree`);
* a mutex or condition-variable call is noted in the registry of initialised objects (`Reg.objs`,
  `HeapReg.syncNote`, `FVM.SyncObjects.Registry.note`), whose entries for a block go at a lifetime
  marker on it (`noteObjsEnd`), in a module of one thread too.

Its block records are `H`'s, its content requests `H`'s run on the base heap (`WithReg.onBase`),
and the thread steps of the instance publish, take back and drop the entries (`Reg.publish`,
`Reg.pull`, `Reg.dropThread`; wired with the thread program, `IR/Concurrency/ThreadReg.lean`).

**On a registry with no other thread's entry and no clocks, in a module that does not spawn** (an
empty one, or the thread's own entries only, as in a run of one thread: `OwnOnly`) every hook is `H`'s (`liveActs_own`, `quiet_own`, `foreignAccess_own`,
`foreignFree_own`); at `H = Mem` the checks are then today's (`checkForeign_own`,
`checkStackFree_own`, `freeForbidden_own`, `accessFree_own`), and the checks run as over the
whole memory, the registry and thread put back (`checkEffect_own`, `checkFree_own`,
`popFrame_own`). The thread program over this heap (`tprogR`, `tstepR`,
`IR/Concurrency/ThreadReg.lean`) publishes and takes back the entries around each step; on an empty
registry a step that roots nothing runs as without them (`tstepR_inert`), and a module that does
not spawn runs over this heap as its one sequential thread (`runThreadsR_seq`). A whole machine
step over `WithReg I Mem` with an inert registry is not proved equal to the step over `Mem`: that
would take a lemma per definition of the semantics, the hooks' call sites above being the only
places the two differ.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Memory
variable {w : Who}

/-- **A heap with the registry**: the heap `H`, the registry of the threads' live rooted
activations, and the thread whose state holds it. -/
structure WithReg (I H : Type) where
  /-- The heap. -/
  base : H
  /-- The registry of the threads' live rooted activations (shared by the threads). -/
  reg : Reg I := ∅
  /-- The running thread: its entries are its own activations', which its `acts` judge. -/
  self : I
  /-- The running thread's part of the clocks (`Reg.hb`), copied by a thread it spawns. -/
  hbl : HbLocal I := {}
  /-- The threads share the base's blocks from the run's start, so `memory(...)`'s exemption tells
  the running thread's stack blocks by its stack (`HeapReg.sinceShared`): set in a module that
  spawns (`threadsInitR`'s `spawns`), for the whole run, so a call's exemption never changes while
  it runs. `false` in a module that does not spawn, whose one thread made every block (`OwnOnly`).
  `true` unless the caller knows the module runs one thread. -/
  ownFrames : Bool := true
  /-- **The running thread's live activations' first accesses to globals' bytes**, innermost first
  (`LocFrame`, `IR/Concurrency/Registry.lean`, section "Globals an activation wrote first"): kept
  while `ownFrames`, synced with its active functions (`LocFrame.sync`, `StG.regEnter`,
  `noteLoc`). A spawned thread starts with none (`StG.child`'s `active` is empty). -/
  locFrames : List LocFrame := []

/-- A state over another heap: the same fields, the heap mapped by `f`. -/
def StG.mapMem {H H' : Type} (f : H → H') (s : StG H) : StG H' :=
  { mem := f s.mem, ticks := s.ticks, addrs := s.addrs, active := s.active, eh := s.eh,
    acts := s.acts, atexit := s.atexit, nextAct := s.nextAct, tagged := s.tagged,
    envHeld := s.envHeld, envKept := s.envKept, deferWhy := s.deferWhy, spawned := s.spawned,
    os := s.os, sig := s.sig }

namespace WithReg

variable {I H : Type}

/-- **The frees `fs` noted** in a state under the clocks (`Reg.noteFree`, stamped with the running
thread's count), and against the ended activations whose exit the running thread has not seen: a
free one of them would forbid but that an environment step that may synchronise may order after
its exit is kept for the end of the step (`Reg.noteGoneFrees`, `Reg.doubts`); nothing when the
clocks do not run. -/
def noteFrees [BEq I] [HeapReg H] (fs : List (BlockId × List (Option Ptr)))
    (s : StG (WithReg I H)) : StG (WithReg I H) :=
  if s.mem.reg.hb then
    let newer := HeapReg.newer s.mem.base
    let reg := fs.foldl (fun r (b, vias) =>
        r.noteFree newer s.mem.self (s.mem.hbl.clock.get s.mem.self) b vias) s.mem.reg
    { s with mem := { s.mem with reg := reg.noteGoneFrees s.mem.self s.mem.hbl.clock fs } }
  else s

/-- **An environment step noted** in a state under the clocks (`Reg.envStep`, stamped with the
running thread's count); nothing when the clocks do not run. -/
def noteEnv [BEq I] (sync : Bool) (before after : Mem) (s : StG (WithReg I H)) :
    StG (WithReg I H) :=
  if s.mem.reg.hb then
    let reg := s.mem.reg.envStep s.mem.self (s.mem.hbl.clock.get s.mem.self) sync before after
    { s with mem := { s.mem with reg } }
  else s

/-- An environment step noted without the clocks: nothing. -/
theorem noteEnv_off [BEq I] {s : StG (WithReg I H)} (hh : s.mem.reg.hb = false) (sync : Bool)
    (before after : Mem) : noteEnv sync before after s = s := by
  simp [noteEnv, hh]

/-- The frees noted without the clocks: nothing. -/
theorem noteFrees_off [BEq I] [HeapReg H] {s : StG (WithReg I H)} (hh : s.mem.reg.hb = false)
    (fs : List (BlockId × List (Option Ptr))) : noteFrees fs s = s := by
  simp [noteFrees, hh]

/-- The base heap. -/
def baseL : Lens (WithReg I H) H where
  get h := h.base
  set b h := { h with base := b }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The base heap's stack. -/
instance instHeapView [BEq I] [HeapView H] : HeapView (WithReg I H) where
  stackL := baseL.comp HeapView.stackL

/-- The base heap's whole memory, on which the clocks read a request's blocks (`CReq.hbOps`). -/
instance instHeapMem [BEq I] [HeapMem H] : HeapMem (WithReg I H) where
  memL := baseL.comp HeapMem.memL

/-- **The registry's hooks**, after the base heap's: the live activations are the base's and the
other threads' entries; quiet when both are; an access judged by the base, then by the other
threads' `noalias` shadows; a free forbidden by the base or by another thread's entry. The mark
test of `memory(...)`'s exemption is, in a module that spawns (`ownFrames`), the base's test for
shared blocks (`HeapReg.sinceShared`: on the running thread's stack) from the run's start,
as at a logging heap in such a module (`LogHeap.ownFrames`); otherwise the base's. `nofree`'s age
test is the base's; the blocks that may be another thread's (`HeapReg.othersBlock`) follow the
mark test: in a module that spawns, the base's for shared blocks (at `Mem`, every block off the
running thread's stack). The activations a pointer's roots name that the running thread's step
does not see (`HeapReg.unseenActs`) are, when a rooted call prunes the roots of its arguments
(`all`, `bindRoots` under `SemCfg.noaliasExact`), the ended calls of other threads whose exit its
clock has not seen (`Reg.unseenGone`): their roots are kept, so an access through such a pointer
unordered with the exit is judged based on the call's `noalias` parameter (`Reg.goneAccess`). The
access check counts them live too, while an access through a `captures` root of such a call is
`unsupported` (`Reg.goneCapturesAfter` off): its roots then pass, and the registry notes the
access's refusal for the end of the step (`Reg.capturesGone`, `Reg.doubts`). A step that reads the
address of a pointer based on such a call's parameter is refused only when that parameter's
`captures` keeps the address private (`HeapReg.unseenBar`, `Reg.unseenGoneBar`: the entry keeps the
call's `Act`). -/
instance instHeapReg [BEq I] [HeapReg H] : HeapReg (WithReg I H) where
  recsOf h := HeapReg.recsOf h.base
  since h := if h.ownFrames then HeapReg.sinceShared h.base else HeapReg.since h.base
  sinceShared h := HeapReg.sinceShared h.base
  newer h := HeapReg.newer h.base
  othersBlock h := if h.ownFrames then HeapReg.othersBlockShared h.base else HeapReg.othersBlock h.base
  othersBlockShared h := HeapReg.othersBlockShared h.base
  liveActs h acts := HeapReg.liveActs h.base acts ++ h.reg.others h.self
  recsAll h := HeapReg.recsAll h.base
  recsList h := HeapReg.recsList h.base
  oneStack h := !h.ownFrames && HeapReg.oneStack h.base
  actsAll h := !h.reg.hb || h.reg.gone.isEmpty
  unseenActs h _ all rs :=
    if (all || !Reg.goneCapturesAfter) && h.reg.hb then h.reg.unseenGone h.self h.hbl.clock rs
    else []
  unseenBar h _ :=
    if !Reg.goneCapturesAfter && h.reg.hb then h.reg.unseenGoneBar h.self h.hbl.clock else []
  quiet h := HeapReg.quiet h.base && h.reg.quiet h.self && (!h.reg.hb || h.reg.gone.isEmpty)
  foreignAccess h b x cands n w := do
    let base := (← HeapReg.foreignAccess h.base b x cands n w).getD h.base
    let reg ← h.reg.foreignAccess h.self b x cands n w
    let reg ← if reg.hb then reg.goneAccess h.self h.hbl.clock b x cands n w else pure reg
    return some { h with base, reg }
  foreignFree h b vias := HeapReg.foreignFree h.base b vias || h.reg.foreignFree h.self b vias ||
    h.reg.hb && h.reg.goneFree h.self h.hbl.clock b vias
  freeNote fs := modify (noteFrees fs)
  envNote sync before after := modify (noteEnv sync before after)
  syncNote h name n k q zero := some <|
    (fun (seen, objs) => (seen, some { h with reg := { h.reg with objs } })) <$>
      FVM.SyncObjects.Registry.note h.reg.objs name n k (q.blk, q.off.toNat) zero

/-- **Run a program of the base heap** on a state over `WithReg I H`: on the base heap, the
registry and the thread left as they are (a content request reads and writes no entry). -/
def onBase [BEq I] [HeapView H] {β : Type} (x : MG H β) : MG (WithReg I H) β :=
  fun o s => (fun r => (r.1, r.2.mapMem fun b => { s.mem with base := b })) <$>
    x.run o (s.mapMem WithReg.base)

end WithReg

/-- **What the clocks see of an access** (`Reg.hb`): a read or a write of `n` bytes at offset `x`
of block `b` at ordering `ao` (`none`: plain; a write of a read-modify-write when `rmw`), or a
fence. -/
inductive HbOp where
  /-- A read. -/
  | rd (b : BlockId) (x n : Nat) (ao : Option Atomic)
  /-- A write. -/
  | wr (b : BlockId) (x n : Nat) (ao : Option Atomic) (rmw : Bool)
  /-- A fence. -/
  | fence (a : Atomic)

/-- The size of block `b` in `m`, `0` if it does not exist. -/
def CReq.blockSize (m : Mem) (b : BlockId) : Nat := ((m.meta? b).map (·.size)).getD 0

/-- A plain access of `n` bytes at `p`, if `p` has provenance. -/
def HbOp.plain (p : PPtr) (n : Nat) (w : Bool) : List HbOp :=
  match p with
  | .val q => if w then [.wr q.blk q.off.toNat n none false] else [.rd q.blk q.off.toNat n none]
  | _ => []

/-! ### The bytes of the exit writes

The exit writes run on the memory as a whole (`memAccess`), so the heaps that judge accesses read
the bytes they write here, as `(block, offset, count)` runs read on the memory before them; each law
says that the write is its runs made poison, so a heap that logs the runs logs exactly the bytes
the write makes poison. -/

/-- **The bytes the access policy's `initializes` poison writes** at a normal return of the shadow
`pr` (`ParamShadow.finalize`, `LangRef c46feed:1885-1886`), from memory `m`: in each range's runs in
the block (`initializesRuns`), the gaps no store marked (`ivGaps`); none on a freed block. -/
def CReq.finalizeRuns (m : Mem) (pr : ParamShadow) : List (BlockId × Nat × Nat) :=
  match m.meta? pr.blk with
  | some k =>
    if k.live == .freed then [] else
    pr.inits.flatMap fun (st, len) =>
      (initializesRuns k.size st len).flatMap fun (o, n) =>
        (ivGaps o n pr.marked).map fun (g, c) => (pr.blk, g, c)
  | none => []

/-- **The bytes the poison of a `dead_on_*` pointer argument `v` writes** at the callee's exit
(`Mem.poisonArg`, extent `n`; `LangRef c46feed:1906-1939`), from memory `m`: the whole block `v`
points into (`n = none`), or the runs of `[v, v + N)` in it (`n = some N`); none for a pointer
without provenance or into a freed or read-only block. -/
def CReq.deadRuns (m : Mem) (n : Option Nat) (v : Val) : List (BlockId × Nat × Nat) :=
  match v with
  | .ptr (.val p) =>
    match m.meta? p.blk with
    | some k =>
      if k.live == .freed || k.readOnly then []
      else match n with
        | none => [(p.blk, 0, k.size)]
        | some n => (initializesRuns k.size p.off.toNat n).map fun (o, c) => (p.blk, o, c)
    | none => []
  | _ => []

/-- **The bytes a parameter `x` with attributes `a` leaves dead** at the callee's exit (`unwind`: by
unwinding; `ParamAttrs.poisonMem`): `deadRuns` at its `deadExtent`; none for a `byval` parameter,
whose copy the caller leaves dead. -/
def CReq.paramDeadRuns (m : Mem) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    List (BlockId × Nat × Nat) :=
  match a.byval, x, a.deadExtent unwind with
  | none, some v, some n => CReq.deadRuns m n v
  | _, _, _ => []

/-- **`initializes` at a return writes its runs**, poison over each. -/
theorem CReq.finalize_eq_foldl_finalizeRuns (pr : ParamShadow) (m : Mem) :
    pr.finalize m = (CReq.finalizeRuns m pr).foldl
      (fun m (b, o, c) => m.writeBytes b o (List.replicate c Byte.poison)) m := by
  unfold ParamShadow.finalize CReq.finalizeRuns
  cases m.meta? pr.blk with
  | none => rfl
  | some k =>
    dsimp only
    split
    · rfl
    · simp only [List.foldl_flatMap, List.foldl_map]

/-- **A `dead_on_*` argument's poison writes its runs**, each made poison. -/
theorem CReq.poisonArg_eq_foldl_deadRuns (m : Mem) (n : Option Nat) (v : Val) :
    m.poisonArg n v = (CReq.deadRuns m n v).foldl (fun m (b, o, c) => m.poisonRange b o c) m := by
  unfold Mem.poisonArg CReq.deadRuns
  split
  · next p =>
    dsimp only
    cases h : m.meta? p.blk with
    | none => rfl
    | some k =>
      dsimp only
      cases (k.live == Live.freed || k.readOnly)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases n with
        | none => simp [Mem.poisonFrom, Mem.poisonRange, h]
        | some n => simp only [List.foldl_map]
      · rfl
  · split <;> simp_all

/-- **A parameter's poison at the exit writes its runs**, each made poison. -/
theorem CReq.poisonMem_eq_foldl_paramDeadRuns (a : ParamAttrs) (unwind : Bool) (x : Option Val)
    (m : Mem) :
    a.poisonMem unwind x m =
      (CReq.paramDeadRuns m a unwind x).foldl (fun m (b, o, c) => m.poisonRange b o c) m := by
  unfold ParamAttrs.poisonMem CReq.paramDeadRuns
  cases a.byval <;> cases x <;> cases a.deadExtent unwind <;>
    first | rfl | exact CReq.poisonArg_eq_foldl_deadRuns m _ _

/-- Plain writes of the runs `rs`, an empty run none (the exit writes, `CReq.hbOps`). -/
def HbOp.runs (rs : List (BlockId × Nat × Nat)) : List HbOp :=
  rs.filterMap fun (b, o, n) => if n = 0 then none else some (.wr b o n none false)

/-- **The accesses of request `r`** answering `v`, the memory `m₀` before it, as the clocks see
them: the logging heap's (`CReq.labels`, `IR/Concurrency/LogHeap.lean`) without the bytes, and
without the writes to a fresh block, which no other thread reaches before its pointer is
published (`calloc`, `realloc`'s new block, a `byval` copy, a global's initialiser). A `cmpxchg`
that did not write is a read at its failure ordering; a read-modify-write reads, then writes. The
exit writes are plain writes of their runs (`CReq.finalizeRuns`, `CReq.deadRuns`,
`CReq.paramDeadRuns`), noted as the thread's other writes are, so the activations another thread
enters later judge them (`RegEntry.enter`), the `dead_on_*` poison included. The
`initializes` poison is judged before it runs as a store through the argument (`checkFinalize`,
`IR/Sem/Frame.lean`): by the running thread's activations below the returning one and by the other
threads' live and ended ones (`checkForeign`, `Reg.foreignAccess`, `Reg.goneAccess`). The
`dead_on_*` poison, exactly the bytes written through the argument (`IR.poisonRecorded`), is not yet:
those bytes were judged at the callee's stores, on its own thread, but another thread's `noalias`
call entered after such a store and live or ended unordered at the exit misses the poison's write of
the byte (a known gap, `Tests/IR/Concurrency/xthread/Pinned.lean`, `deadGap`). -/
def CReq.hbOps {β : Type} (r : CReq β) (v : β) (m₀ : Mem) : List HbOp :=
  match r, v with
  | .load _ t (.val q) _ _ ao _ _, _ => [.rd q.blk q.off.toNat t.storeSize ao]
  | .store _ t (.val q) _ _ ao _, _ => [.wr q.blk q.off.toNat t.storeSize ao false]
  | .rmw t (.val q) _ _ upd fail _, res =>
    let x := q.off.toNat
    let n := t.storeSize
    match res with
    | .agg [_, _] =>
      if cmpxchgOk res then [.rd q.blk x n (some upd), .wr q.blk x n (some upd) true]
      else [.rd q.blk x n (some fail)]
    | _ => [.rd q.blk x n (some upd), .wr q.blk x n (some upd) true]
  | .fence a, _ => [.fence a]
  | @CReq.copy _ _ d s n _, _ => HbOp.plain s n false ++ HbOp.plain d n true
  | .memset d _ n _, _ => HbOp.plain d n true
  | .readCStr p max _, bs => HbOp.plain p (Libc.cStrBytes bs.length max) false
  | .byvalBytes p n _ _, _ => HbOp.plain p n false
  | .realloc p n _ _, q =>
    if q = Ptr.null then [] else
      HbOp.plain p (min n (match p with | .val o => CReq.blockSize m₀ o.blk | _ => 0)) false
  | .lifetime true (.val q), _ =>
    HbOp.plain (.val { q with off := 0 }) (CReq.blockSize m₀ q.blk) true
  | .maskCopied (.val d) (.val s) ur, _ =>
    ur.map fun y => .wr d.blk (d.off.toNat + (y - s.off.toNat)) 1 none false
  | .storeBack p n _, _ => if n = 0 then [] else HbOp.plain p n true
  | .poisonAt b size offs, _ => (offs.filter (· < size)).map fun y => .wr b y 1 none false
  | .poisonRun b o n, _ => if n = 0 then [] else [.wr b o n none false]
  | .finalize pr, _ => HbOp.runs (CReq.finalizeRuns m₀ pr)
  | .poisonArg n v, _ => HbOp.runs (CReq.deadRuns m₀ n v)
  | .poisonParam a unwind x, _ => HbOp.runs (CReq.paramDeadRuns m₀ a unwind x)
  | _, _ => []

/-- **The block whose storage request `r` starts or ends a lifetime of** (`lifetime.start`,
`lifetime.end` on a pointer with provenance): the synchronisation objects registered in it go
(`Reg.objs`, `WithReg.noteObjsEnd`). -/
def CReq.objsEnd {β : Type} : CReq β → Option BlockId
  | .lifetime _ (.val q) => some q.blk
  | _ => none

/-- **The block of the kept global request `r` allocated as `v`** (`CReq.allocGlobal` with `kept`,
`Module.locKept`), if any. -/
def CReq.keptBlk {β : Type} : CReq β → β → Option BlockId
  | .allocGlobal _ _ _ _ _ _ _ true, p => some p.blk
  | _, _ => none

namespace WithReg

variable {I H : Type}

/-- The registry's objects in block `b` dropped (`Reg.objs`). -/
def dropObjs (b : BlockId) (h : WithReg I H) : WithReg I H :=
  { h with reg := { h.reg with objs := FVM.SyncObjects.Registry.drop h.reg.objs (·.1 == b) } }

/-- **The objects of a block whose storage request `r` starts or ends a lifetime of, dropped**
(`CReq.objsEnd`): a mutex initialised again in a block after `lifetime.end` and `lifetime.start` is
a new object, not an initialisation of an initialised one. A lifetime's end is not a free, so it is
not judged against the activations, live or ended (LangRef marks the object dead,
`LangRef c46feed:24699-24700`). -/
def noteObjsEnd [BEq I] [HeapView H] {β : Type} (r : CReq β) : MG (WithReg I H) Unit :=
  match r.objsEnd with
  | some b => modify fun (s : StG (WithReg I H)) => s.setMem (dropObjs b s.mem)
  | none => pure ()

/-- No lifetime marker, no object dropped. -/
theorem noteObjsEnd_none [BEq I] [HeapView H] {β : Type} {r : CReq β} (hr : r.objsEnd = none) :
    noteObjsEnd (I := I) (H := H) r = pure () := by
  unfold noteObjsEnd; rw [hr]

/-- **Thread `t`'s access `op` under the clocks**: kept for later entries (`Reg.noteAcc`, stamped
before a release ticks the thread), and its synchronisation (`HbLocal.read`, `Reg.write`,
`HbLocal.fence`). -/
def noteOp [BEq I] (t : I) (h : WithReg I H) : HbOp → WithReg I H
  | .rd b x n ao =>
    let reg := h.reg.noteAcc t (h.hbl.clock.get t) b x n false
    { h with reg, hbl := match ao with
      | some a => h.hbl.read reg a b x n
      | none => h.hbl }
  | .wr b x n ao rmw =>
    let (reg, hbl) := (h.reg.noteAcc t (h.hbl.clock.get t) b x n true).write h.hbl t ao rmw b x n
    { h with reg, hbl }
  | .fence a => { h with hbl := h.hbl.fence t a }

/-- Block `b` is a global's in memory `m`: a writable global's (`Kind.global`), not a constant's
or code's. -/
def globalBlk (m : Mem) (b : BlockId) : Bool := (m.meta? b).any (·.kind == .global)

/-- **The accesses `ops` are an update's**: a read-modify-write or a compare-exchange that wrote,
whose write `CReq.hbOps` marks `rmw`. -/
def HbOp.upd (ops : List HbOp) : Bool := ops.any fun | .wr _ _ _ _ rmw => rmw | _ => false

/-- **A kept global's block `k` recorded** (`Reg.locKept`), if any. -/
def noteKept (k : Option BlockId) (h : WithReg I H) : WithReg I H :=
  match k with
  | some b => { h with reg := { h.reg with locKept := b :: h.reg.locKept } }
  | none => h

/-- **The running thread's access `op` to a global's bytes noted** (`IR/Concurrency/Registry.lean`,
section "Globals an activation wrote first"), `active` its active functions and `m₀` the memory
before the access: its frames synced with `active` (`LocFrame.sync`) and each noting the access
(`LocFrame.note`); a write is the last of its bytes (`Reg.noteLocWrite`). An armed foreign read
(`Reg.armedForeign`) is noted `unsupported` for the end of the step (`Reg.locWhy`, `Reg.doubts`,
raised by `Reg.settle` after every UB of the step): a request cannot note it in `StG.deferWhy`,
which is outside the heap (`StG.nonHeap`). An update's accesses (`upd`, `HbOp.upd`) are noted as
accesses only: its read is never refused, its write arms no activation and is no byte's last
write, as the claim reads an update (`Bind/LocViol.lean`), since GlobalOpt never localizes a global
that has an `atomicrmw` or `cmpxchg` user (same section). Accesses to a kept global's block
(`Reg.locKept`, `Module.locKept`), to other blocks, and fences are not noted. -/
def noteLoc [BEq I] (active : List FnId) (m₀ : Mem) (upd : Bool) (h : WithReg I H) :
    HbOp → WithReg I H
  | .rd b x n _ =>
    if globalBlk m₀ b && !h.reg.locKept.contains b then
      let frames := LocFrame.sync active h.locFrames
      let self := h.self
      let reg := if !upd && h.reg.armedForeign self frames b x n then
          { h.reg with doubts := h.reg.doubts ++ [(self, Reg.locWhy)] }
        else h.reg
      { h with locFrames := frames.map (LocFrame.note b x n false), reg }
    else h
  | .wr b x n _ rmw =>
    if globalBlk m₀ b && !h.reg.locKept.contains b then
      { h with locFrames := (LocFrame.sync active h.locFrames).map (LocFrame.note b x n !rmw),
               reg := if rmw then h.reg else h.reg.noteLocWrite h.self active b x n }
    else h
  | .fence _ => h

/-- **The running thread's accesses of request `r` noted**, answering `v` from the memory `m₀`
(`CReq.hbOps`): under the clocks (`Reg.hb`) by `noteOp`, and in a module that spawns
(`ownFrames`) by `noteLoc`, after a kept global's block is recorded (`noteKept`). Only the heap
changes. The accesses to globals' bytes are noted here, on
every content request, and not in `checkForeign`: the access check's fast path (`StG.accessFree`)
skips `checkForeign` whenever no other thread's activation has a parameter shadow (`Reg.quiet`),
the common case, which `noteLoc` must see as well. -/
def noteAccess [BEq I] {β : Type} (r : CReq β) (v : β) (m₀ : Mem) (s : StG (WithReg I H)) :
    StG (WithReg I H) :=
  let s := if s.mem.reg.hb then s.setMem ((r.hbOps v m₀).foldl (noteOp s.mem.self) s.mem) else s
  if s.mem.ownFrames then
    s.setMem ((r.hbOps v m₀).foldl (noteLoc s.active m₀ (HbOp.upd (r.hbOps v m₀)))
      (noteKept (r.keptBlk v) s.mem))
  else s

/-- Without the clocks, in a module that does not spawn, no access is noted. -/
theorem noteAccess_off [BEq I] {β : Type} (r : CReq β) (v : β) (m₀ : Mem) {s : StG (WithReg I H)}
    (hh : s.mem.reg.hb = false) (hf : s.mem.ownFrames = false) : noteAccess r v m₀ s = s := by
  simp [noteAccess, hh, hf]

/-- Noting an access changes only the heap. -/
theorem noteAccess_nonHeap [BEq I] {β : Type} (r : CReq β) (v : β) (m₀ : Mem)
    (s : StG (WithReg I H)) : (noteAccess r v m₀ s).nonHeap = s.nonHeap := by
  unfold noteAccess
  dsimp only
  split <;> split <;> rfl

/-- **The content requests are the base heap's**, run on it (`onBase`); whole when the base is.
The running thread's accesses are then noted (`noteAccess`): under the clocks (`Reg.hb`, `noteOp`)
what synchronises it with the other threads and what the activations it enters later judge, and in
a module that spawns (`ownFrames`, `noteLoc`) its accesses to globals' bytes, an armed foreign read
refused at the end of the step. A lifetime marker
drops the synchronisation objects registered in its block (`noteObjsEnd`). The OS requests are the
base heap's, run on it (`onBase`), and noted nowhere: only the main thread runs them (`Sys.onMain`).
-/
instance instLHeap [BEq I] [LHeap H] [HeapMem H] : LHeap (WithReg I H) where
  access w r := do
    let m₀ ← getMem
    let v ← onBase (LHeap.access w r)
    modify (noteAccess r v m₀)
    noteObjsEnd r
    return v
  wholeL := (LHeap.wholeL (H := H)).map baseL.comp
  osReq w r := onBase (LHeap.osReq (H := H) w r)

/-- **A program of the base heap run on it writes only what it writes there** (`onBase`). -/
theorem fixes_onBase [BEq I] [HeapView H] {β : Type} {x : MG H β} (h : Fixes StG.nonHeap x) :
    Fixes StG.nonHeap (onBase (I := I) x) :=
  Fixes.of_run fun o s l r s' hr => by
    have e : (onBase (I := I) x).run o s =
        (fun r => (r.1, r.2.mapMem fun b => { s.mem with base := b })) <$>
          x.run o (s.mapMem WithReg.base) := rfl
    rw [e] at hr
    cases hx : x.run o (s.mapMem WithReg.base) with
    | div t => rw [hx] at hr; cases hr
    | ret l' y =>
      rw [hx] at hr
      obtain ⟨r', s''⟩ := y
      cases hr
      exact h.run hx

/-- **An OS program of the base heap run on it writes only what it writes there** (`onBase`). -/
theorem fixes_onBase_os [BEq I] [HeapView H] {β : Type} {x : MG H β} (h : Fixes StG.nonHeapOs x) :
    Fixes StG.nonHeapOs (onBase (I := I) x) :=
  Fixes.of_run fun o s l r s' hr => by
    have e : (onBase (I := I) x).run o s =
        (fun r => (r.1, r.2.mapMem fun b => { s.mem with base := b })) <$>
          x.run o (s.mapMem WithReg.base) := rfl
    rw [e] at hr
    cases hx : x.run o (s.mapMem WithReg.base) with
    | div t => rw [hx] at hr; cases hr
    | ret l' y =>
      rw [hx] at hr
      obtain ⟨r', s''⟩ := y
      cases hr
      exact h.run hx

/-- **The registry's heap writes only the heap and the counters when its base does**: the base's
request on the base (`onBase`), the clocks' notes in the heap. -/
instance [BEq I] [LHeap H] [HeapMem H] [LHeapFrame H] : LHeapFrame (WithReg I H) where
  access w r := by
    show Fixes (@StG.nonHeap (WithReg I H)) ((getMem : MG (WithReg I H) Mem) >>= fun m₀ =>
      onBase (I := I) (LHeap.access (H := H) w r) >>= fun v =>
      (modify (noteAccess r v m₀) : MG (WithReg I H) Unit) >>= fun _ => noteObjsEnd r >>= fun _ =>
        pure v)
    refine Fixes.bind (by unfold getMem; fixes_steps) fun m₀ => ?_
    refine Fixes.bind (fixes_onBase (LHeapFrame.access w r)) fun v => ?_
    refine Fixes.bind (Fixes.modify' fun s => ?_) fun _ => Fixes.bind ?_ fun _ => Fixes.pure' _
    · exact noteAccess_nonHeap r v m₀ s
    · unfold noteObjsEnd; split
      · exact Fixes.modify' fun _ => rfl
      · exact Fixes.pure' _
  freeNote fs := by
    show Fixes (@StG.nonHeap (WithReg I H))
      (modify (noteFrees (I := I) (H := H) fs) : MG (WithReg I H) Unit)
    exact Fixes.modify' fun s => by unfold noteFrees; split <;> rfl
  osReq w r := fixes_onBase_os (LHeapFrame.osReq (H := H) w r)

/-- The shared part of a heap with the registry: the base's shared part and the registry. -/
def shL [LShared H] : Lens (WithReg I H) (LShared.Sh H × Reg I) where
  get h := (LShared.shL.get h.base, h.reg)
  set x h := { h with base := LShared.shL.set x.1 h.base, reg := x.2 }
  get_set x h := by simp only [Lens.get_set]
  set_get h := by simp only [Lens.set_get]
  set_set x y h := by simp only [Lens.set_set]

/-- **A heap with the registry is shared** with the registry: the base's shared part and the
registry are the threads'. A child starts on the base's child heap with the registry as it stands;
its `self` is its parent's until the thread program sets the child's id. The wake-up view and the
events are the base's. -/
instance instLShared [BEq I] [LShared H] [HeapMem H] : LShared (WithReg I H) :=
  { (inferInstance : LHeap (WithReg I H)) with
    Sh := LShared.Sh H × Reg I
    shL := shL
    child := fun h => { h with base := LShared.child h.base }
    shHeap := fun x => LShared.shHeap x.1
    setQueues := fun q x => (LShared.setQueues q x.1, x.2)
    joins? := fun x => LShared.joins? x.1
    setJoins := fun j x => (LShared.setJoins j x.1, x.2)
    Ev := LShared.Ev H
    ext := fun x x' => LShared.ext x.1 x'.1
    stack_sh :=
      ⟨fun t h => (LShared.stack_sh (H := H)).get_setT t.1 h.base, fun k h => by
        show (LShared.shL.get (HeapView.stackL.set k h.base), h.reg) = (LShared.shL.get h.base, h.reg)
        rw [LShared.stack_sh.getT_set]⟩ }

/-! ## The hooks -/

section Hooks

variable [BEq I] [HeapReg H] (h : WithReg I H)

@[simp] theorem recsOf_eq : HeapReg.recsOf h = HeapReg.recsOf h.base := rfl
@[simp] theorem since_eq : HeapReg.since h =
    if h.ownFrames then HeapReg.sinceShared h.base else HeapReg.since h.base := rfl
@[simp] theorem sinceShared_eq : HeapReg.sinceShared h = HeapReg.sinceShared h.base := rfl
@[simp] theorem newer_eq : HeapReg.newer h = HeapReg.newer h.base := rfl

@[simp] theorem liveActs_eq (acts : List Act) :
    HeapReg.liveActs h acts = HeapReg.liveActs h.base acts ++ h.reg.others h.self := rfl

@[simp] theorem quiet_eq : HeapReg.quiet h =
    (HeapReg.quiet h.base && h.reg.quiet h.self && (!h.reg.hb || h.reg.gone.isEmpty)) := rfl

@[simp] theorem foreignFree_eq (b : BlockId) (vias : List (Option Ptr)) :
    HeapReg.foreignFree h b vias =
      (HeapReg.foreignFree h.base b vias || h.reg.foreignFree h.self b vias ||
        h.reg.hb && h.reg.goneFree h.self h.hbl.clock b vias) := rfl

/-- The live activations of `liveActs` are those of `Reg.live`, after the base's. -/
theorem liveActs_any (acts : List Act) (a : Nat) :
    (HeapReg.liveActs h acts).any (·.id == a) = h.reg.live h.self (HeapReg.liveActs h.base acts) a :=
  (Reg.live_eq_others ..).symm

/-! ### On a registry with no other thread's entry: the base heap's hooks -/

variable {h}

/-- The registry holds the running thread's entries only, its clocks do not run (`Reg.hb`), and
the module does not spawn (`ownFrames`): as in a run of one thread. -/
def OwnOnly (h : WithReg I H) : Prop :=
  (∀ e ∈ h.reg.entries, (e.thread == h.self) = true) ∧ h.reg.hb = false ∧ h.ownFrames = false

omit [HeapReg H] in
theorem ownOnly_empty (b : H) (t : I) :
    OwnOnly ({ base := b, self := t, ownFrames := false } : WithReg I H) :=
  ⟨fun _ he => (nomatch he), rfl, rfl⟩

/-- In a module that does not spawn the mark test is the base heap's. -/
theorem since_own (ho : OwnOnly h) : HeapReg.since h = HeapReg.since h.base := by
  simp [ho.2.2]

/-- In a module that does not spawn the blocks that may be another thread's are the base heap's. -/
theorem othersBlock_own (ho : OwnOnly h) : HeapReg.othersBlock h = HeapReg.othersBlock h.base := by
  show (if h.ownFrames then HeapReg.othersBlockShared h.base else HeapReg.othersBlock h.base) = _
  simp [ho.2.2]

theorem liveActs_own (ho : OwnOnly h) (acts : List Act) :
    HeapReg.liveActs h acts = HeapReg.liveActs h.base acts := by
  simp [Reg.others_own ho.1]

theorem quiet_own (ho : OwnOnly h) : HeapReg.quiet h = HeapReg.quiet h.base := by
  simp [Reg.quiet_own ho.1, ho.2.1]

theorem foreignFree_own (ho : OwnOnly h) (b : BlockId) (vias : List (Option Ptr)) :
    HeapReg.foreignFree h b vias = HeapReg.foreignFree h.base b vias := by
  simp [Reg.foreignFree_own ho.1, ho.2.1]

/-- An access judged by the base alone: the registry left as it is. -/
theorem foreignAccess_own (ho : OwnOnly h) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w : Bool) :
    HeapReg.foreignAccess h b x cands n w =
      (HeapReg.foreignAccess h.base b x cands n w).map
        fun o => some { h with base := o.getD h.base } := by
  show (do
    let base := (← HeapReg.foreignAccess h.base b x cands n w).getD h.base
    let reg ← h.reg.foreignAccess h.self b x cands n w
    let reg ← if reg.hb then reg.goneAccess h.self h.hbl.clock b x cands n w else pure reg
    return some { h with base, reg }) = _
  rw [Reg.foreignAccess_own ho.1]
  cases HeapReg.foreignAccess h.base b x cands n w <;>
    simp only [bind, Except.bind, pure, Except.pure, ho.2.1, Bool.false_eq_true, ↓reduceIte] <;> rfl

end Hooks

/-! ## Over the whole memory with no other thread's entry: today's checks -/

section Mem

variable [BEq I] {s : StG (WithReg I Mem)}

/-- The state over the whole memory, with the registry and thread dropped. -/
abbrev StG.base (s : StG (WithReg I Mem)) : St := s.mapMem WithReg.base

theorem liveActs_own_mem (ho : OwnOnly s.mem) : s.liveActs = s.acts := by
  simp [StG.liveActs, liveActs_own ho]

/-- The registry's heap sees every activation it holds: its clocks do not run, so no ended call
is unseen (`HeapReg.unseenActs`). -/
theorem liveActsFor_own_mem (ho : OwnOnly s.mem) (rs : List Root) (all : Bool) :
    s.liveActsFor rs all = s.acts := by
  have hu : HeapReg.unseenActs s.mem s.nextAct all rs = [] := by
    show (if (all || !Reg.goneCapturesAfter) && s.mem.reg.hb then _ else []) = []
    simp [ho.2.1]
  simp only [StG.liveActsFor, hu]
  exact liveActs_own_mem ho

theorem accessFree_own (ho : OwnOnly s.mem) : s.accessFree = (StG.base s).accessFree := by
  simp [StG.accessFree, quiet_own ho, StG.mapMem]

theorem freeForbidden_own (ho : OwnOnly s.mem) (b : BlockId) (vias : List (Option Ptr)) :
    s.freeForbidden b vias = (StG.base s).freeForbidden b vias := by
  simp [StG.freeForbidden, foreignFree_own ho, StG.mapMem]

/-- Without another thread's entry, the registry's heap judges every block's age. -/
theorem freeAgeUnknown_own (ho : OwnOnly s.mem) (b : BlockId) (via : Option Ptr) :
    s.freeAgeUnknown b via = false := by
  simp [StG.freeAgeUnknown, othersBlock_own ho]

theorem exemptUnknown_own (ho : OwnOnly s.mem) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w : Bool) : s.exemptUnknown b x cands n w = false := by
  simp [StG.exemptUnknown, othersBlock_own ho]

/-- **The other threads' access check is nothing** without another thread's entry: the state is
unchanged. -/
theorem checkForeign_own (ho : OwnOnly s.mem) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w : Bool) (o : Orc) :
    (checkForeign s b x cands n w).run o s = .ret [] (.ok (), s) := by
  have hf := foreignAccess_own ho b x cands n w
  simp only [HeapReg.foreignAccess_mem] at hf
  have hl : HeapReg.liveActs s.mem [] = [] := by rw [liveActs_own ho]; rfl
  unfold checkForeign
  rw [exemptUnknown_own ho, hf, hl]
  show (modify (·.setMem { s.mem with base := s.mem.base }) : MG (WithReg I Mem) Unit).run o s = _
  rfl

/-- **A free of the thread's stack is not another thread's to forbid** without another thread's
entry. -/
theorem checkStackFree_own (ho : OwnOnly s.mem) (bs : Stack → List BlockId) (o : Orc) :
    (checkStackFree bs).run o s = .ret [] (.ok (), s) := by
  have hq : HeapReg.quiet s.mem = true := by simp [quiet_own ho]
  unfold checkStackFree
  rw [SemM.run_bind]
  show (T.ret [] (Except.ok s, s) >>= _) = _
  simp only [T.ret_bind, hq, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  show T.ret [] (Except.ok (), noteFrees _ s) = _
  rw [noteFrees_off ho.2.1]

/-- **The access check is today's** without another thread's entry: the live activations are the
thread's own. -/
theorem accessCheckIn_own (ho : OwnOnly s.mem) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w mk : Bool) :
    accessCheckIn s b x cands n w mk = accessCheckIn (StG.base s) b x cands n w mk := by
  unfold accessCheckIn; rw [liveActsFor_own_mem ho, since_own ho]; rfl

theorem accessCheck_own (ho : OwnOnly s.mem) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w mk : Bool) :
    accessCheck s b x cands n w mk = accessCheck (StG.base s) b x cands n w mk := by
  unfold accessCheck
  rw [accessCheckIn_own ho, accessCheckIn_own (s := s.errnoView) ho]
  rfl

theorem accessVerdict_own (ho : OwnOnly s.mem) (q : Ptr) (n : Nat) (w mk : Bool) :
    accessVerdict s q n w mk = accessVerdict (StG.base s) q n w mk := by
  have hb : HeapReg.othersBlock s.mem = none := by rw [othersBlock_own ho]; rfl
  rw [St.accessVerdict_eq]
  simp only [accessVerdict, hb]
  unfold accessVerdictIn; simp only [accessCheck_own ho]; rw [since_own ho]; rfl

/-- The state over `WithReg I Mem` that a state `t` over the whole memory stands for, with `s`'s
registry and thread. -/
abbrev StG.lift (s : StG (WithReg I Mem)) (t : St) : StG (WithReg I Mem) :=
  t.mapMem fun m => { s.mem with base := m }

/-- A program that reads the state first runs on that state. -/
private theorem run_get_bind' {σ β : Type} (f : σ → SemM Outcome σ Event β) (o : Orc) (s : σ) :
    (get >>= f).run o s = (f s).run o s := by
  rw [SemM.run_bind]; show (T.ret [] (Except.ok s, s) >>= _) = _; simp

/-- **The effect check is today's** without another thread's entry: run on the state over the
whole memory, the registry and thread put back. -/
theorem checkEffect_own (ho : OwnOnly s.mem) (p : PPtr) (n : Nat) (w : Bool) (o : Orc) :
    (checkEffect p n w).run o s =
      (fun r => (r.1, StG.lift s r.2)) <$> (checkEffect p n w : M (List Nat)).run o (StG.base s) := by
  have hA := accessFree_own ho
  unfold checkEffect
  rw [run_get_bind', run_get_bind', hA]
  by_cases hF : (StG.base s).accessFree = true
  · simp only [hF, ↓reduceIte, SemM.run_pure, T.map_ret]; rfl
  · simp only [hF, Bool.false_eq_true, ↓reduceIte]
    cases p with
    | val q =>
      simp only [checkForeign_mem, pure_bind]
      rw [SemM.run_bind, checkForeign_own ho, T.ret_bind, accessVerdict_own ho]
      simp only [T.prepend_nil]
      cases hv : accessVerdict (StG.base s) q n w true with
      | error why => rfl
      | ok r =>
        rcases r with _ | ⟨k, acts, pz, ur⟩
        · rfl
        · rfl
    | noprov a => rfl
    | poison => rfl

theorem freeForbiddenVia_own (ho : OwnOnly s.mem) (b : BlockId) (via : Option Ptr) :
    s.freeForbiddenVia b via = (StG.base s).freeForbiddenVia b via := by
  cases via <;> simp only [StG.freeForbiddenVia, freeForbidden_own ho] <;> rfl

theorem freeWhy_own (ho : OwnOnly s.mem) (b : BlockId) (via : Option Ptr) :
    s.freeWhy b via = (StG.base s).freeWhy b via := by
  simp only [StG.freeWhy, StG.placedNewer, foreignFree_own ho, othersBlock_own ho]; rfl

/-- **The free check is today's** without another thread's entry. -/
theorem checkFree_own (ho : OwnOnly s.mem) (b : BlockId) (via : Option Ptr) (o : Orc) :
    (checkFree b via).run o s =
      (fun r => (r.1, StG.lift s r.2)) <$> (checkFree b via : M Unit).run o (StG.base s) := by
  unfold checkFree
  rw [run_get_bind', run_get_bind', freeForbiddenVia_own ho]
  split
  · rw [freeWhy_own ho, freeAgeUnknown_own ho, St.freeAgeUnknown_eq]; rfl
  · show T.ret [] (Except.ok (), noteFrees _ s) = _
    rw [noteFrees_off ho.2.1]; rfl

/-- A write of the block records runs on the base memory. -/
theorem memWrite_own (f : Mem → Except Outcome Mem) (o : Orc) :
    (memWrite f).run o s =
      (fun r => (r.1, StG.lift s r.2)) <$> (memWrite f : M Unit).run o (StG.base s) := by
  have h0 : s.view = s.mem.base := rfl
  have h1 : (StG.base s).view = s.mem.base := rfl
  simp only [memWrite, getMem, setMem, bind_assoc, pure_bind]
  rw [run_get_bind', run_get_bind', h0, h1]
  rcases h : f s.mem.base with e | m <;> rfl

/-- **A request runs on the base memory** without another thread's entry: the clocks do not run and
the module does not spawn, so it notes nothing (`noteAccess`), and the registry and thread are put
back; a lifetime marker excepted, which drops the objects registered in its block
(`noteObjsEnd`). -/
theorem access_own (ho : OwnOnly s.mem) {β : Type} (r : CReq β) (hr : r.objsEnd = none) (o : Orc) :
    (LHeap.access w r).run o s =
      (fun r => (r.1, StG.lift s r.2)) <$> (LHeap.access w r : M β).run o (StG.base s) := by
  show (getMem >>= fun m₀ => onBase (LHeap.access (H := Mem) w r) >>= fun v =>
    (modify (noteAccess r v m₀) : MG (WithReg I Mem) Unit) >>=
    fun _ => noteObjsEnd r >>= fun _ => pure v : MG (WithReg I Mem) β).run o s = _
  simp only [getMem, bind_assoc, pure_bind, noteObjsEnd_none hr]
  rw [run_get_bind', SemM.run_bind,
    show (onBase (I := I) (LHeap.access (H := Mem) w r)).run o s =
      (fun r => (r.1, StG.lift s r.2)) <$> (LHeap.access w r : M β).run o (StG.base s) from rfl]
  generalize (LHeap.access w r : M β).run o (StG.base s) = x
  rcases x with ⟨l, ⟨e | v, t⟩⟩ | d
  · simp only [T.map_ret, T.ret_bind, T.pure_eq, T.prepend_ret, List.append_nil]
  · have hm : ∀ (f : StG (WithReg I Mem) → StG (WithReg I Mem)) (σ : StG (WithReg I Mem)),
        (modify f : MG (WithReg I Mem) Unit).run o σ = .ret [] (.ok (), f σ) := fun _ _ => rfl
    simp only [T.map_ret, T.ret_bind, SemM.run_bind, hm, SemM.run_pure, T.prepend_ret,
      List.append_nil]
    -- the clocks do not run and the module does not spawn: `hb` and `ownFrames` are `false`
    obtain ⟨⟨b, ⟨en, hd, kp, ll, hb⟩, sf, hl, of⟩⟩ := s
    obtain rfl : hb = false := ho.2.1
    obtain rfl : of = false := ho.2.2
    rfl
  · rfl

/-- **An activation's exit is today's** without another thread's entry: nothing. -/
theorem actExit_own (ho : OwnOnly s.mem) (o : Orc) :
    (LHeap.access w .actExit : MG (WithReg I Mem) Unit).run o s = .ret [] (.ok (), s) := by
  rw [access_own ho _ rfl]; rfl

/-- **The frame pop is today's** without another thread's entry. -/
theorem popFrame_own (ho : OwnOnly s.mem) (o : Orc) :
    (popFrame).run o s =
      (fun r => (r.1, StG.lift s r.2)) <$> (popFrame : M Unit).run o (StG.base s) := by
  unfold popFrame
  simp only [access_actExit_mem, pure_bind]
  rw [SemM.run_bind, actExit_own ho, T.ret_bind, T.prepend_nil]
  dsimp only
  rw [SemM.run_bind, access_own ho _ rfl, SemM.run_bind]
  generalize (LHeap.access (H := Mem) w .popFrame : M Unit).run o (StG.base s) = x
  rcases x with ⟨l, ⟨e | v, t⟩⟩ | d
  · simp only [T.map_ret, T.ret_bind, T.pure_eq, T.prepend_ret, List.append_nil]
  · have hm : ∀ (f : StG (WithReg I Mem) → StG (WithReg I Mem)) (σ : StG (WithReg I Mem)),
        (modify f : MG (WithReg I Mem) Unit).run o σ = .ret [] (.ok (), f σ) := fun _ _ => rfl
    simp only [T.map_ret, T.ret_bind, hm, run_modify, T.prepend_ret, List.append_nil] <;> rfl
  · rfl

end Mem

end WithReg

end LLVM2Lean.IR
