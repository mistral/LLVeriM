import LLVM2Lean.IR.Concurrency.Bind.Guess
import LLVM2Lean.IR.Concurrency.ThreadExec
import FVM.Libraries.Concurrency.Pool.LetterFirst
import FVM.Libraries.Concurrency.Pool.Readings
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# Running a module under LangRef's race rule

(docs: memory model and atomic orderings, "Sampling runs under the race rule")

An executable sampler of LangRef's race rule, after what the LLVM bindings under the rule accept
(`llvmPoison`, `IR/Concurrency/Bind/Poison.lean`): runs whose non-racing reads read the latest
write logged before them, as on the logging heap, and whose **racing reads read poison**. Its runs
are samples that no theorem ties to the bindings' model (*What a run is tied to*, below).

* **The poisoning heap** (`PMem`): the logging heap (`LogMem`, `IR/Concurrency/LogHeap.lean`),
  whole (so `printf` runs), with a set of reads that read poison, each a log position and the
  bytes read there (`PRead`: a request at that position reading other bytes is another access,
  the run having drifted from the one that found the race, and is not poisoned). A load or a
  `byval` copy's read at such a position runs with poison bytes in place (as the guessing heap's
  reads run with the guessed bytes, `guessRead`); a copy (`memcpy`, `memmove`) copies poison bytes
  from its source, whose bytes stay (as `gCopy`); each is logged as a read of poison. A C string's
  read (whose extent depends on the bytes it reads), `realloc`'s read, a failed compare-exchange
  and a volatile load's or copy's read at such a position are `unsupported` (a racing volatile
  read's value is the target's, not poison: LangRef `c46feed:4150-4154`), so a fixpoint's run is
  one where every racing read read poison. It is a logging heap (`LogHeap`) over the memory with the reads to poison (`PThread`),
  so, as on the logging heap, an `unordered` access is `unsupported` in a module that spawns
  (`LogHeap.ordered`, LogHeap's module doc).
* **The rule's racing reads of a run** (`ruleRacy`): happens-before by the clock pass over the log
  (`ruleAccs`, `hbAccs`, `FVM/Libraries/Memory/Races/Hb.lean`): program order, spawns and joins, a
  barrier phase's arrivals and synchronising drops before its leaves (`HbRun.step`), and
  synchronises-with from a release write or update, or an atomic write after a release fence, to
  an acquire read or update that reads it, or to an acquire fence after an atomic read that reads
  it, each at the system scope (a `singlethread` one synchronises with no other thread's,
  `AccMode.across`); a read reads the latest overlapping write logged before it, an update
  continues the release sequence of the write it reads (C++20's, through updates), and a poisoned
  read reads nothing. Only accesses of the exact same bytes
  synchronise: a read (or an update) whose write has another extent acquires nothing from it and
  continues no release sequence (LangRef `c46feed:4202-4206`, `:4260-4266`: a release write
  synchronises with a *perfectly overlapping* acquire, through perfectly overlapping
  read-modify-writes), so the two are left to race. A read is racing when two accesses among it
  and the writes it may see race (`Graph.RacyRead`): a write it may see overlaps it, is not after
  it in happens-before, and no write covering the read happens between them; two accesses race
  when they overlap, one writes, one is not atomic or the two have different extents (LangRef
  `c46feed:4138-4146`: two atomic accesses race unless they access the exact same bytes), and
  neither happens before the other. The run's data races themselves, as pairs of accesses, are
  `rulePairs`.
* **The run** (`ruleRunWith`, `ruleRun` at the reference configuration from `main`): run with no
  poisoned read, take the run's racing reads, run again with those poisoned, until the poisoned
  reads are the run's racing reads (a fixpoint: the reads it poisoned are the racing reads
  `ruleRacy` finds in its log, so the rule would accept the run if the model accepts it with the
  other reads' latest writes; an argument, not a theorem), at most `rounds` times (`ruleFix`,
  whatever the pool program).
* **Each run is silent** (`pRunSilWith`, `LetterFirst.step`,
  `FVM/Libraries/Concurrency/Pool/LetterFirst.lean`): a thread whose move ends in UB is silenced,
  takes no further move, and the other threads go on under the seed's choices among the threads not
  silenced; an exit or another fault that is not UB ends the run; the fuel bounds the whole run, and
  a cap the steps after the first UB (`ruleExtension`, 100000 by default: a thread waiting for one
  silenced spins until it; such a run is cut, `RuleOut.extensionCut`). The reference judgement after
  UB is letter-first (`LetterFirst.Reports`, `FVM/Libraries/Concurrency/Pool/LetterFirst.lean`): a
  thread stops at its UB, the other threads go on, and the model judges the whole log, so a write
  another thread logs after a read's UB can make that read racing. A run truncated at the UB loses
  that write, so the rounds could alternate between poisoning the read (the run ends in UB before
  the write) and not (the write races with it), with no fixpoint. A finished silent run is a run
  with silenced threads, the runs letter-first judges (`LetterFirst.End.Inv.run`, through
  `pRunSilWith_done`): a silenced thread writes nothing after its UB, so no read races with a write
  LangRef does not define. The run is recorded up to its first fault (`SHaltG.rrun`,
  `LetterFirst.End.out`): the verdict is the first fault, also when the fuel runs out after it, and
  the standard output is the output before it; the rule judges the whole log. `--races` keeps the
  truncating run (`pRunWith`): its races are those of the record's run.
* **The readings of a faulting move** (`ruleFixReadings`, docs: readings of LangRef, "What a
  faulting instruction keeps"). LangRef does not say whether an instruction whose behaviour is
  undefined still made the writes it logged before its check failed, nor whether one that is UB
  whatever it read still made its reads (`Reading`, `FVM/Libraries/Concurrency/Pool/Readings.lean`).
  Each silent run records its silenced threads' faulting moves (`MoveSpans`, `silSpanTap`,
  `RRun.spans`). When a round's faulting move logged a memory access (`RuleOut.faultAccess`), the
  fixpoint is run again under each reading, its racing reads read off the log without what the
  reading drops (`ruleAccsR`, `ruleDrops`, each dropped access keeping its place): the whole log,
  the faulting moves' writes dropped, their accesses dropped. The sampler does not decide whether a
  move is UB whatever its oracle: the reading that drops such a move's accesses drops those of every
  faulting move, so the two readings that do are sampled as one; a run whose faulting moves would
  need different readings is not sampled. When the readings' outcomes agree (all UB, or the same
  outcome) the verdict stands; when they differ the verdict is `readingsdiffer`, which the
  interpreter reports as `unsupported`: no claim. Otherwise every reading's fixpoint is the whole
  log's, run for run, and none is run again.
* **The heap** of each run: in a module that spawns each run is over the poisoning heap with
  the registry of live rooted activations (`RPMem`, `pRunRSilWith`, `ruleRunRWith`), as the
  interpreter's record runs over `RMem`: the registry's UB (another thread's access or free
  against a live call's `noalias`, `nofreeobj` or `nofree`, a `captures` root of another thread's
  live call) is a UB of the run under the rule as it is the record's, in every round. `ruleRun` and
  `pRun` pick the registry as the record does. `memory(...)`'s exemption is the record's as well:
  in a module that spawns both heaps tell a thread's stack blocks by its frames from the run's start
  (`WithReg.ownFrames`, `LogHeap.ownFrames`, docs: threads and GPU launches, "A call's own allocas
  across threads"), so no verdict differs by the heap.
* **A GPU launch under the rule** (`ruleLaunchWith`): `Bind/RuleLaunch.lean`, the same fixpoint
  over a launch's pool program, whose `memory(...)` exemption keeps the block-count test of the
  launch over the whole memory (`pLaunchInit`).

Each run follows one pool oracle (a seed's schedule, `POrc.ofSeed`, or the interpreter's seeded
oracles; a launch's, `launchPOrc`): the races found are those of
that schedule's run, and a verdict under the rule is that run's, not the program's. Neither says anything of the schedules
not run; a program with no race found has no race *in the runs taken*. The interpreter's `--races`
and `--race-rule` (`Interp.lean`) report them as such.

**What a run is tied to.** A silent run that finishes within its fuel keeps `LetterFirst.End.Inv` of the
pool program it runs (`pRunSilWith_done`, `pRunRSilWith_done`; a launch's, `pLaunchSilWith_done`,
`Bind/RuleLaunch.lean`): `tprogG` over the poisoning heap (`tprogR` with the registry,
`launchProg` over `Regioned PMem`), from a start that holds the poisoned reads `P`. With a first fault it is then a letter-first report of
that program for every model of runs over its events (`Ev Event LogEv`) that accepts its log
(`LetterFirst.End.Inv.reports`), and with none it ends as the truncating run (`LetterFirst.End.Inv.sound`). No
binding judges such logs. The bindings under the rule judge another program, `tprogG` at the
guessing heap `GMem pick`, whose events are byte accesses (`BAcc`), under
`(llvmPoison sm rs obs).wholeModel` (`Bind/Poison.lean`, `Bind/Whole.lean`), and no theorem
relates a run over `PMem` (its reads at `P` poisoned by the heap, its racing reads found by
`ruleRacy`, its fixpoint checked by `ruleFix`) to a run of that program the model accepts. So a
verdict under the rule is a sample of the rule, which no theorem ties to the bindings' model. A tie
would take, for a fixpoint, a run of `tprogG` at `GMem pick` that reads what the run over `PMem`
reads (poison at `P`), whose log the model accepts, with `ruleRacy`'s reads the racing reads of
that log's graph (`Graph.RacyRead`); it is not built.

What it does not do: a read-modify-write that races is reported (`racyOther`), not poisoned, and
the run is then not a fixpoint; a partial overlap poisons the whole access (the rule poisons only
the racing bytes), and hiding needs a write covering the whole read: both add poison, never remove
it. What the logging heap does not log is not judged: `printf`'s format reads, the environment
step's accesses other than an external call's `initializes` writes (the heap is whole: they act on
the memory, unlogged; the `initializes` writes are `poisonRun` requests, logged as the calling
thread's writes), and the end of an object's lifetime (LogHeap's module doc; the access policy's
exit writes are logged). A faulting move's own events stay in the log the whole-log reading judges,
as letter-first (`LetterFirst.Reports`) keeps them: a write that a step logs before its UB in the
same step (the note's §3.1 class 2, which LLVM's safety judgement
`ReportsJ (Judge.ubAlways notWrite notAccess p po)` and the weaker
`ReportsJ (Judge.keep notWrite)` both drop) can make another thread's read racing, so poisoned, or
keep the rounds from a fixpoint. When such a move logged an access, `ruleFixReadings` also samples
the readings that drop its writes or its accesses (*The readings of a faulting move*, above).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory

/-! ## The poisoning heap -/

/-- **A read to poison**: its log position and the bytes it reads, as the run that found it racing
logged them. A request at that position that reads other bytes is another access, not poisoned:
the run has drifted from the one that found the race. Runs of one schedule agree up to their first
difference, and a run continued past a thread's UB (`pRunSilWith`) differs after it: the silenced
thread no longer makes its later accesses, so the positions after its UB name other threads'
accesses. -/
abbrev PRead := Nat × AccLoc

/-- **The poisoning heap's thread part**: the memory, and the reads that read poison, by log position
and bytes; a spawned thread keeps them. -/
structure PThread where
  /-- The memory. -/
  mem : Mem
  /-- The reads that read poison. -/
  poison : List PRead := []

/-- The poisoning heap's memory. -/
def PThread.memL : Lens PThread Mem where
  get p := p.mem
  set m p := { p with mem := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The poisoning heap's stack is its memory's. -/
instance instHeapViewPThread : HeapView PThread where
  stackL := PThread.memL.comp Mem.stackL

/-- No other thread's activation reaches the poisoning heap: the hooks' defaults; the mark tests
are its memory's (`instHeapRegMem`), and so are the blocks that may be another thread's once the
threads share them (`HeapReg.othersBlockShared`: off the running thread's stack). -/
instance instHeapRegPThread : HeapReg PThread where
  recsOf p := p.mem.meta?
  actsAll _ := false
  since _ mark b := decide (mark ≤ b)
  sinceShared := HeapView.ownSince
  othersBlockShared p := some fun _ b => !HeapView.ownStack p b

/-- The poisoning heap holds its memory, on which its requests run (`memAccess`). -/
instance instHeapMemPThread : HeapMem PThread where
  memL := PThread.memL

/-- **The poisoning heap's thread part is shared** as a whole memory is: its memory's heap; a
spawned thread starts on an empty stack and keeps the poisoned reads. -/
instance instLogPartPThread : LogPart PThread where
  Sh := Heap
  shL := PThread.memL.comp memHeapL
  child p := { p with mem := p.mem.heap.toMem {} }
  shHeap h := h
  setQueues q h := { h with queues := q }
  joins? h := some h.joins
  setJoins j h := { h with joins := j }
  stack_sh := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The poisoning heap**: the logging heap (`LogHeap`) over the memory with the reads that read
poison. -/
abbrev PMem := LogHeap PThread LogEv

/-- A request run on the memory, its accesses logged (as on the logging heap). -/
def pLogged {β : Type} (r : CReq β) : MG PMem β := do
  let m₀ ← getMem
  let v ← memAccess r
  let m₁ ← getMem
  LogHeap.appendLog (r.labels m₀ v m₁)
  return v

/-- **A load that reads poison**: run with poison bytes at `x`, the memory's bytes put back, logged
as a read of poison. -/
def pPoisonLoad {β : Type} (r : CReq β) (x : AccLoc) : MG PMem β := do
  let m₀ ← getMem
  let mp := m₀.writeBytes x.blk x.off (List.replicate x.size .poison)
  setMem mp
  let v ← tryCatch (memAccess r) fun e => do setMem m₀; throw e
  setMem (restoreAt (← getMem) m₀ x)
  LogHeap.appendLog (r.labels mp v mp)
  return v

/-- **A copy whose read reads poison**: the copy run with poison bytes at its source `xs`, then the
source's bytes put back and the destination `xd` keeping what the copy wrote (as the guessing
heap's `gCopy`, so an overlapping `memmove` keeps its result), logged as a read of poison and the
write. -/
def pPoisonCopy (r : CReq Unit) (xs xd : AccLoc) : MG PMem Unit := do
  let m₀ ← getMem
  let mp := m₀.writeBytes xs.blk xs.off (List.replicate xs.size .poison)
  setMem mp
  tryCatch (memAccess r) fun e => do setMem m₀; throw e
  let m₁ ← getMem
  let m₂ := (restoreAt m₁ m₀ xs).writeBytes xd.blk xd.off (m₁.readBytes xd.blk xd.off xd.size)
  setMem m₂
  LogHeap.appendLog (r.labels mp () m₂)

/-- The start of the answer to a read the rule says to poison that the heap cannot poison
(`ruleRunWith` stops there). -/
def pUnpoisonable : String := "race rule: the read to poison is "

/-- The rest of the answer to a volatile read the rule says to poison (`what`: `load` or `copy`):
a racing volatile read's value is the target's, which poison does not stand for (LangRef
`c46feed:4150-4154`). -/
def pVolatile (what : String) : String :=
  s!"a volatile {what}'s (a racing volatile read's value is the target's, LangRef \
    c46feed:4150-4154)"

/-- The request about to run reads the bytes `x` at a poisoned log position, with those bytes: its
first access is its read. -/
def pRacing (x : AccLoc) : MG PMem Bool := do
  let s ← get
  let P := s.mem.mem.poison
  return !P.isEmpty && P.contains (s.mem.log.length, x)

/-- The request about to run reads from `q` at a poisoned log position whose read starts there
(a C string's or `realloc`'s read, whose extent the request does not give before it runs). -/
def pRacingFrom (q : Ptr) : MG PMem Bool := do
  let s ← get
  let P := s.mem.mem.poison
  return !P.isEmpty && P.any fun (n, y) =>
    n == s.mem.log.length && y.blk == q.blk && y.off == q.off.toNat

/-- **The poisoning heap's requests** (module doc), before the refusal of `unordered`
(`LogHeap.ordered`, after a request that runs without UB): a load, a `byval` copy's read and a
copy's read at a poisoned log position read poison; a C string's read, `realloc`'s read, a failed
compare-exchange and a volatile load's or copy's read there are `unsupported`; every request is
logged. -/
def pAccess : {β : Type} → CReq β → MG PMem β
  | _, r@(.load _ t p _ _ _ _ vol) =>
    match p with
    | .val q => do
      if ← pRacing (.of q t) then
        if vol then unsupported (pUnpoisonable ++ pVolatile "load")
        pPoisonLoad r (.of q t)
      else pLogged r
    | _ => pLogged r
  | _, r@(.store ..) => pLogged r
  | _, r@(@CReq.copy _ _ d s n vol) =>
    match s, d with
    | .val qs, .val qd => do
      if ← pRacing (CReq.locAt qs n) then
        if vol then unsupported (pUnpoisonable ++ pVolatile "copy")
        pPoisonCopy r (CReq.locAt qs n) (CReq.locAt qd n)
      else pLogged r
    | _, _ => pLogged r
  | _, r@(.byvalBytes p n _ _) =>
    match p with
    | .val q => do
      if ← pRacing (CReq.locAt q n) then pPoisonLoad r (CReq.locAt q n) else pLogged r
    | _ => pLogged r
  | _, r@(.readCStr p ..) =>
    match p with
    | .val q => do
      if ← pRacingFrom q then
        unsupported (pUnpoisonable ++ "a C string's (its extent depends on its bytes)")
      pLogged r
    | _ => pLogged r
  | _, r@(.realloc p ..) =>
    match p with
    | .val q => do
      if ← pRacingFrom q then unsupported (pUnpoisonable ++ "realloc's")
      pLogged r
    | _ => pLogged r
  | _, r@(.rmw t p ..) =>
    match p with
    | .val q => do
      if ← pRacing (.of q t) then unsupported (pUnpoisonable ++ "a compare-exchange's")
      pLogged r
    | _ => pLogged r
  | _, r@(.fixedOf _) => memAccess r
  | _, r@(.liveOf _) => memAccess r
  | _, r@(.alloca ..) => memAccess r
  | _, r@(.malloc ..) => memAccess r
  | _, r@(.allocGlobal ..) => memAccess r
  | _, r@(.allocFunc ..) => memAccess r
  | _, r@(.free ..) => memAccess r
  | _, r@(.freeCopy ..) => memAccess r
  | _, r@(.pushFrame ..) => memAccess r
  | _, r@(.popFrame) => memAccess r
  | _, r@(.freeStack _) => memAccess r
  | _, r@(.stacksave ..) => memAccess r
  | _, r@(.stackrestore ..) => memAccess r
  | _, r@(.setHidden ..) => memAccess r
  | _, r@(.setFrameHidden ..) => memAccess r
  | _, r@(.setNoModRef ..) => memAccess r
  | _, r@(.setRegion ..) => memAccess r
  | _, r@(.actMark _) => memAccess r
  | _, r@(.actExit) => memAccess r
  | _, r@(.liveHeap) => memAccess r
  | _, r@(.expose _) => memAccess r
  | _, r => pLogged r

/-- **The poisoning heap's requests** (`pAccess`, before the refusal of `unordered`,
`LogHeap.ordered`); it is whole: `printf` and the environment step run on its memory. -/
instance instLogAccessPThread : LogAccess PThread LogEv where
  run _ r := pAccess r
  wholeL := some HeapMem.memL

section PFrame

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_memAccess _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_appendLog _)
local macro_rules | `(tactic| fixes_unfold) => `(tactic| dsimp only)

private theorem fixes_pLogged {β : Type} (r : CReq β) : Fixes StG.nonHeap (pLogged r) := by
  unfold pLogged; fixes_steps

private theorem fixes_pPoisonLoad {β : Type} (r : CReq β) (x : AccLoc) :
    Fixes StG.nonHeap (pPoisonLoad r x) := by
  unfold pPoisonLoad; fixes_steps
  all_goals exact Fixes.tryCatch' (fixes_memAccess _) fun _ => by fixes_steps

private theorem fixes_pPoisonCopy (r : CReq Unit) (xs xd : AccLoc) :
    Fixes StG.nonHeap (pPoisonCopy r xs xd) := by
  unfold pPoisonCopy; fixes_steps
  all_goals exact Fixes.tryCatch' (fixes_memAccess _) fun _ => by fixes_steps

private theorem fixes_pRacing (x : AccLoc) : Fixes StG.nonHeap (pRacing x) := by
  unfold pRacing; fixes_steps

private theorem fixes_pRacingFrom (q : Ptr) : Fixes StG.nonHeap (pRacingFrom q) := by
  unfold pRacingFrom; fixes_steps

local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_pLogged _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_pPoisonLoad _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_pPoisonCopy _ _ _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_pRacing _)
local macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_pRacingFrom _)

/-- **The poisoning heap's requests write only the heap and the oracle counters** (`pAccess`): a
read at a poisoned log position runs the memory's request on poisoned bytes and puts them back;
every request is logged. -/
theorem fixes_pAccess {β : Type} (r : CReq β) : Fixes StG.nonHeap (pAccess r) := by
  cases r <;> (unfold pAccess; fixes_steps)

/-- The poisoning heap's own requests write only the heap and the oracle counters
(`fixes_pAccess`), so it has the frame law (`instLHeapFrameLogHeap`). -/
instance : LogAccessFrame PThread LogEv where
  run _ r := fixes_pAccess r

end PFrame

/-- The pool's start over the poisoning heap, the reads `P` reading poison, `spawns` as
`LogHeap.spawns` (pass `Module.spawns`). -/
def pThreadsInit (P : List PRead) (setup : MG PMem CallTarget) (spawns : Bool := true) :
    Cfg (StG PMem) LogSh Event (TCtlG PMem) Ret :=
  let s : StG PMem := { mem := { mem := { mem := Mem.empty, poison := P }, spawns } }
  Cfg.init (shLens.get s) s (.init setup)

/-! ## Happens-before and the rule's racing reads -/

/-- A logged access as the rule reads it (`HbRec`): its log position, thread, clock, label, the
clock a read synchronising with it acquires (a write's or an update's), and the write it reads
from. -/
abbrev RAcc := LogAcc

/-- **The accesses of a run, with their clocks**, oldest first, the reads `P` poisoned (a read at a
position of `P` with other bytes is not: `PRead`): happens-before by the clock pass (`hbAccs`,
`FVM/Libraries/Memory/Races/Hb.lean`) at the logging heap's locations (`logHb`). A poisoned read
reads nothing, so it acquires nothing and continues no release sequence. -/
def ruleAccs (P : List PRead) (evs : List (Ev Event LogEv)) : List RAcc :=
  hbAccs logHb (fun pos x => P.contains (pos, x)) evs

/-- `w` and `r` overlap. -/
def RAcc.overlaps (a b : RAcc) : Bool :=
  match a.lab.loc?, b.lab.loc? with
  | some x, some y => x.overlaps y
  | _, _ => false

/-- `w`'s location covers `r`'s. -/
def RAcc.covers (w r : RAcc) : Bool :=
  match w.lab.loc?, r.lab.loc? with
  | some x, some y => x.blk == y.blk && x.off ≤ y.off && y.off + y.size ≤ x.off + x.size
  | _, _ => false

/-- **`a` and `b` race** (`HbRec.races` at `logHb`): they overlap, one writes, one is not atomic or
the two have different extents (LangRef `c46feed:4138-4146`), and neither happens before the
other. -/
def RAcc.races (a b : RAcc) : Bool := HbRec.races logHb a b

/-- `a` happens before `b` (`HbRec.hb`). -/
def RAcc.hb (a b : RAcc) : Bool := HbRec.hb a b

/-- The latest access of each thread among `as` (oldest first). -/
def latestPerThread (as : List RAcc) : List RAcc :=
  as.foldl (fun acc a => a :: acc.filter (·.tid != a.tid)) []

/-- **The racing reads of a run** under the rule, as log positions: those of `as` racing with, or
seeing racing, writes they may see. A write `w` is hidden from a read `r` when a write covering
`r` happens between them; it is enough to look at the latest such covering write of each thread:
happens-before by vector clocks is transitive and contains program order, so `w` is before one of
them iff it is before its thread's latest. That keeps the pass quadratic, not cubic, in the writes
to one location (a lock's word in a loop); `LLVM2Lean/Tests/IR/Concurrency/Races.lean` checks it against the
search over every covering write. -/
def ruleRacy (as : List RAcc) : List Nat :=
  let ws := as.filter fun a => a.lab.isW
  (as.filter fun r => r.lab.isR).filterMap fun r =>
    let near := ws.filter fun w => w.pos != r.pos && w.overlaps r
    let hide := latestPerThread (near.filter fun w' => w'.covers r && w'.hb r)
    let may := near.filter fun w => !r.hb w && !(hide.any fun w' => w.hb w')
    let S := r :: may
    if S.any fun a => S.any fun b => a.races b then some r.pos else none

/-- **The data races of a run** under the rule's happens-before (`RAcc.races`), as pairs (earlier,
later) of its accesses `as` (oldest first), in the log order of the later one. -/
def rulePairs (as : List RAcc) : List (RAcc × RAcc) := hbPairs logHb as

/-! ## The run -/

/-- How a run under the rule ended: its verdict (`ret`, `ub`, `unsupported`, another outcome,
`timeout`), its exit status, its standard output, the poisoned positions, the racing
read-modify-writes (not poisoned), and the number of runs it took. -/
structure RuleOut where
  /-- The verdict. -/
  verdict : String
  /-- The exit status (`ret`), or `0`. -/
  value : Nat := 0
  /-- The standard output. -/
  stdout : String := ""
  /-- The message of a `ub` or `unsupported` verdict. -/
  detail : String := ""
  /-- The poisoned log positions. -/
  poison : List Nat := []
  /-- The poisoned reads, by position and bytes (`PRead`). -/
  poisonReads : List PRead := []
  /-- The racing reads that are read-modify-writes (not poisoned). -/
  racyOther : List Nat := []
  /-- The runs taken. -/
  rounds : Nat := 0
  /-- Whether the poisoned reads are the run's racing reads. -/
  fixed : Bool := false
  /-- The threads of the last run silenced at their UB, in the order of their UB (`LetterFirst.step`). -/
  silenced : List Tid := []
  /-- Whether a run was cut at its cap of steps after its first UB (`ruleExtension`). -/
  extensionCut : Bool := false
  /-- Whether a run's faulting move logged a memory access, which a reading of what a faulting
  move keeps may drop (`ruleFixReadings`). -/
  faultAccess : Bool := false
  /-- Each sampled reading and its verdict, when the readings were sampled (`ruleFixReadings`). -/
  readings : List (String × String) := []
  /-- The most faulting moves of one run that logged a memory access (`RRun.faultMoves`): with two
  or more, a reading may judge one as UB whatever its oracle and another not, a mixture the
  sampler does not sample (`ruleFixReadings`). -/
  faultMoves : Nat := 0
  deriving Repr

/-- The verdict of a pool run's end, over the heap `H` whose shared part is `μ` (the poisoning heap,
alone or with the registry), its threads' controls `C` (`TCtlG` for `main`'s threads, `LCtl` for
a launch's). A resource limit (`oom`, `stackOverflow`) reads `timeout` and a cut run `cut`, as
`llvm2lean-run`'s record reads them (`Interp.lean`, `endRecord`), so that `scripts/litmus/rule.py`
and `run_ll.py` count the same run alike: no behaviour. -/
def ruleVerdict {μ H C : Type} (r : Out (StG H) μ Outcome Event C Ret) : String × Nat × String :=
  match r.1 with
  | .ok () => ("stop", 0, "")
  | .error (_, .err (.exit c)) => ("ret", c.toNat, "")
  | .error (_, .err (.ub w)) => ("ub", 0, w)
  | .error (_, .err (.unsupported w)) => ("unsupported", 0, w)
  | .error (_, .err .oom) => ("timeout", 0, "out of memory")
  | .error (_, .err .stackOverflow) => ("timeout", 0, "stack budget exceeded")
  | .error (_, .err (.cut w)) => ("cut", 0, w)
  | .error (_, .err e) => ("other", 0, (repr e).pretty)
  | .error (_, .join _ _) => ("ub", 0, "join fault")
  | .error (_, .bar _ _) => ("ub", 0, "barrier fault")

/-- How a pool run over the heap `H` whose shared part is `μ` ends, its threads' controls `C`
(`Out`). -/
abbrev PPOutG (μ H C : Type) := Out (StG H) μ Outcome Event C Ret

/-- How a pool run over the poisoning heap ends, its threads' controls `C`. -/
abbrev PPOutC (C : Type) := PPOutG LogSh PMem C

/-- How a pool run of `main`'s threads over the poisoning heap ends. -/
abbrev PPOut := PPOutC (TCtlG PMem)

/-- How the fuelled pool loop over the heap `H` whose shared part is `μ` halts, logging the
poisoning heap's accesses, its threads' controls `C`: its events, and its end, its last
configuration, or nothing (`Exec.Halt`). -/
abbrev PHaltG (μ H C : Type) :=
  Exec.Halt (Ev Event LogEv) (Nat × Cfg (StG H) μ Event C Ret) (PPOutG μ H C)

/-- How the fuelled pool loop over the poisoning heap halts, its threads' controls `C`. -/
abbrev PHaltC (C : Type) := PHaltG LogSh PMem C

/-- How the fuelled pool loop of `main`'s threads over the poisoning heap halts. -/
abbrev PHalt := PHaltC (TCtlG PMem)

/-- The events of a halted run, whatever its end. -/
def PHaltG.evs {μ H C : Type} : PHaltG μ H C → Array (Ev Event LogEv)
  | .done evs _ | .outOfFuel evs _ | .stuck evs => evs

/-- **A run the rule judges**, over the heap `H` whose shared part is `μ`, its threads' controls
`C`: the run as recorded (`PHaltG`: its events and its end up to its first fault, as the
truncating run's), its whole log, which the rule judges, and the threads silenced at their UB, in
the order of their UB (none in a truncating run). -/
structure RRun (μ H C : Type) where
  /-- The run as recorded, up to its first fault. -/
  record : PHaltG μ H C
  /-- The whole log. -/
  log : Array (Ev Event LogEv)
  /-- The threads silenced at their UB. -/
  silenced : List Tid := []
  /-- The run was cut at its cap of steps after its first UB (`LetterFirst.End.cut`). -/
  cut : Bool := false
  /-- The positions `[a, b)` in the log of the silenced threads' faulting moves' events
  (`MoveSpans`); none when they were not recorded. -/
  spans : List (Nat × Nat) := []

/-- **The default cap of a silent run after its first UB** (`--race-rule-extension`): pool steps.
A thread waiting for one silenced at its UB spins until the cap; a cut run is a prefix of the
uncut one, so it can miss a racing write (no fixpoint, `unsupported`), never make a verdict
defined that the uncut run would not. -/
def ruleExtension : Nat := 100000

/-- A truncating run, judged as recorded. -/
def PHaltG.rrun {μ H C : Type} (h : PHaltG μ H C) : RRun μ H C := { record := h, log := h.evs }

/-- How the fuelled silent loop (`LetterFirst.step`,
`FVM/Libraries/Concurrency/Pool/LetterFirst.lean`) over the heap `H` whose shared part is `μ` halts,
logging the poisoning heap's accesses, its threads' controls `C`: its events, and its end, its last
state, or nothing. -/
abbrev SHaltG (μ H C : Type) :=
  Exec.Halt (Ev Event LogEv) (LetterFirst.State (StG H) μ Outcome Event C Ret)
    (LetterFirst.End (StG H) μ Outcome Event C Ret)

/-- Whether a run's end is a read to poison that the heap cannot poison (`pAccess`). -/
def unpoisonableEnd {μ σ C : Type} : Except (Tid × Fault Outcome) Unit × Cfg σ μ Event C Ret → Bool
  | (.error (_, .err (.unsupported w)), _) => w.startsWith pUnpoisonable
  | _ => false

/-- **A silent run as the rule judges it** (`RRun`): recorded up to its first fault, as the
truncating run ends (`LetterFirst.End.out`), also when the fuel ran out after it; its whole log judged; its
silenced threads. A run that ends at a read to poison that the heap cannot poison is recorded with
that end, whatever its first fault: the run the rule asks for cannot be built, and `ruleFix` stops
there with `unsupported`. -/
def SHaltG.rrun {μ H C : Type} : SHaltG μ H C → RRun μ H C
  | .done evs e =>
    let sil := (e.st.silenced.map (·.1)).reverse
    if unpoisonableEnd (e.stop, e.st.cfg) then
      { record := .done evs (e.stop, e.st.cfg), log := evs, silenced := sil, cut := e.cut }
    else
      { record := .done (match e.st.first with
          | some f => evs.extract 0 f.len
          | none => evs) e.out,
        log := evs, silenced := sil, cut := e.cut }
  | .outOfFuel evs s =>
    { record := match s.first with
        | some f => .done (evs.extract 0 f.len) (.error (f.tid, f.fault), f.cfg)
        | none => .outOfFuel evs (s.n, s.cfg),
      log := evs, silenced := (s.silenced.map (·.1)).reverse }
  | .stuck evs => { record := .stuck evs, log := evs }

/-- **A silent loop that finishes within its fuel is the silent run** (`LetterFirst.run`), with the same
cap, events and end. -/
theorem silLoop_done {σ μ ε E C R M : Type} (p : Prog σ μ ε E C R M) (po : POrc)
    (k : Cfg σ μ E C R) (cap : Option Nat) (fuel : Nat) {out : Array (Ev E M)}
    {e : LetterFirst.End σ μ ε E C R}
    (h : (Exec.loop (LetterFirst.step p po cap) id (fun _ _ _ => ()) fuel #[] () (LetterFirst.State.init k)).1 =
      .done out e) :
    LetterFirst.run p po k cap = .ret out.toList e := by
  generalize hl : Exec.loop (LetterFirst.step p po cap) id (fun _ _ _ => ()) fuel #[] () (LetterFirst.State.init k) = r at h
  obtain ⟨h₁, ⟨⟩⟩ := r
  subst h
  obtain ⟨t, ht, hi⟩ := Exec.loop_done _ _ _ fuel #[] () (LetterFirst.State.init k) out e () hl
  simp only [List.nil_append] at ht
  rw [ht]
  exact hi

/-- **A silent loop whose fuel ran out has made a silent run** to its last state, which keeps the
invariant (`LetterFirst.State.Inv`): reached with its silenced threads, its first fault ending a truncating
run whose trace is a prefix of the events. -/
theorem silLoop_outOfFuel {σ μ ε E C R M : Type} (p : Prog σ μ ε E C R M) (po : POrc)
    (k : Cfg σ μ E C R) (cap : Option Nat) (fuel : Nat) {out : Array (Ev E M)}
    {s : LetterFirst.State σ μ ε E C R}
    (h : (Exec.loop (LetterFirst.step p po cap) id (fun _ _ _ => ()) fuel #[] () (LetterFirst.State.init k)).1 =
      .outOfFuel out s) :
    s.Inv p po k out.toList := by
  generalize hl : Exec.loop (LetterFirst.step p po cap) id (fun _ _ _ => ()) fuel #[] () (LetterFirst.State.init k) = r at h
  obtain ⟨h₁, ⟨⟩⟩ := r
  subst h
  obtain ⟨t, ht, hs⟩ := Exec.loop_outOfFuel _ _ _ fuel #[] () (LetterFirst.State.init k) out s () hl
  simp only [List.nil_append] at ht
  rw [ht]
  simpa using LetterFirst.star_inv hs (LetterFirst.State.init_inv p po k)

/-- **Each thread's latest move in a silent run**: the thread and the positions `[a, b)` of the
move's events in the run's events. A silenced thread makes no move after its UB, so its entry is
its faulting move. -/
abbrev MoveSpans := List (Tid × Nat × Nat)

/-- **The tap that records them** (`Exec.loop`'s): the thread the scheduler picks from `s`, as
`LetterFirst.step` picks it, and the events of its move. A step that moves no thread (a cut run, a move that
ends the run before it starts) emits nothing; it may record an empty span for a thread not
silenced, which nothing reads. -/
def silSpanTap {ε μ σ C R E M : Type} (po : POrc) (sp : MoveSpans) (s : LetterFirst.State σ μ ε E C R)
    (l : List (Ev E M)) : MoveSpans :=
  match s.ready[po.sched s.n % s.ready.length]? with
  | some i => (i, s.len, s.len + l.length) :: sp.filter (·.1 != i)
  | none => sp

/-- **A loop's halt does not depend on its tap.** -/
theorem loop_fst_tap {X Y E O O' : Type} (step : X → T E (X ⊕ Y)) (tap : O → X → List E → O)
    (tap' : O' → X → List E → O') : ∀ (n : Nat) (acc : Array E) (o : O) (o' : O') (x : X),
    (Exec.loop step id tap n acc o x).1 = (Exec.loop step id tap' n acc o' x).1
  | 0, _, _, _, _ => rfl
  | n + 1, acc, o, o', x => by
    simp only [Exec.loop]
    rcases step x with ⟨l, x' | y⟩ | d
    · exact loop_fst_tap step tap tap' n _ _ _ x'
    · rfl
    · rfl

/-- **A silent run as the rule judges it, with its silenced threads' faulting moves** (`RRun`,
`SHaltG.rrun`): the spans the tap recorded (`silSpanTap`) of the threads silenced. -/
def SHaltG.rrunSpans {μ H C : Type} (h : SHaltG μ H C) (sp : MoveSpans) : RRun μ H C :=
  let r := h.rrun
  { r with spans := sp.filterMap fun (t, a, b) => if r.silenced.contains t then some (a, b) else none }

/-! ### Compiling the semantics at the poisoning heap in stages

The compiler specialises the thread step at each heap it runs on, and charges the whole of it to
the first declaration that runs there, against that declaration's heartbeats; it then reuses the
specialisation. The three definitions below run the step's parts at `PMem`, a part each, so that
`pRunWith` and each of them stay well within the limit. They only stage the compilation. -/

/-- The machine step at `PMem`, as the main thread (`sstep`'s). -/
def pMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG PMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `PMem` (`tstep` in a module that does not spawn). -/
def pSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG PMem) : MG PMem (TCtlG PMem ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `PMem` (`tstepT`'s). -/
def pMachThread (cfg : SemCfg) (m : Module) (t : Tid) (s : MState CallTarget CallFrame Ret) :
    MG PMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- **One pool run over the poisoning heap**: from `setup` (module initialisation and the entry
call), under configuration `cfg` and pool oracle `po` (the threads' oracles and the schedule; a
seed's schedule is `POrc.ofSeed N`), the loads at `P` poisoned, at most `fuel` pool steps (`Exec.loop`
over `poolStep`, as the interpreter's `runPoolN` on `Mem`). -/
def pRunWith (cfg : SemCfg) (m : Module) (setup : MG PMem CallTarget) (po : POrc) (fuel : Nat)
    (P : List PRead) : PHalt :=
  (Exec.loop (poolStep (tprogG (H := PMem) cfg m) po) id (fun _ _ _ => ()) fuel #[] ()
      (0, pThreadsInit P setup m.spawns)).1

/-- **One silent run over the poisoning heap** (`LetterFirst.step`,
`FVM/Libraries/Concurrency/Pool/LetterFirst.lean`): as `pRunWith`, but a thread whose move ends in
UB is silenced, takes no further move, and the other threads go on, the scheduler's answers picking
among the threads not silenced; an exit or another fault that is not UB ends the run; at most `fuel`
steps in all, and at most `ext` after the first UB (`ruleExtension`; the run is then cut,
`LetterFirst.End.cut`). A finished run is a run with silenced threads (`pRunSilWith_done`), the runs
letter-first, the reference judgement after UB, judges (`LetterFirst.Reports`): a write another
thread logs after a thread's UB is in the log the rule judges, as LangRef keeps the other threads'
operations in the execution. It is a run of `tprogG` over the poisoning heap, not of the program the
bindings judge (module doc, *What a run is tied to*). -/
def pRunSilWith (cfg : SemCfg) (m : Module) (setup : MG PMem CallTarget) (po : POrc)
    (fuel ext : Nat) (P : List PRead) : SHaltG LogSh PMem (TCtlG PMem) :=
  (Exec.loop (LetterFirst.step (tprogG (H := PMem) cfg m) po (some ext)) id (fun _ _ _ => ()) fuel #[] ()
      (LetterFirst.State.init (pThreadsInit P setup m.spawns))).1

/-- **The silent run with its moves' spans** (`silSpanTap`): `pRunSilWith`'s run
(`pRunSilSpansWith_fst`) and each thread's latest move. -/
def pRunSilSpansWith (cfg : SemCfg) (m : Module) (setup : MG PMem CallTarget) (po : POrc)
    (fuel ext : Nat) (P : List PRead) : SHaltG LogSh PMem (TCtlG PMem) × MoveSpans :=
  Exec.loop (LetterFirst.step (tprogG (H := PMem) cfg m) po (some ext)) id (silSpanTap po) fuel #[] []
    (LetterFirst.State.init (pThreadsInit P setup m.spawns))

theorem pRunSilSpansWith_fst (cfg : SemCfg) (m : Module) (setup : MG PMem CallTarget)
    (po : POrc) (fuel ext : Nat) (P : List PRead) :
    (pRunSilSpansWith cfg m setup po fuel ext P).1 = pRunSilWith cfg m setup po fuel ext P :=
  loop_fst_tap _ _ _ _ _ _ _ _

/-- **The poisoning heap with the registry** of the threads' live rooted activations (`WithReg`,
`IR/Concurrency/WithReg.lean`): the heap a module that spawns runs on under the rule, as its record
runs on `RMem` (`runPoolRN`), so that an activation's `noalias`, `nofreeobj` and parameter `nofree`
limits and its `captures` roots bind every thread in every round of the rule too. -/
abbrev RPMem := WithReg Tid PMem

/-- The shared part of the poisoning heap with the registry: the poisoning heap's and the
registry. -/
abbrev RPSh := LogSh × Reg Tid

/-- The pool's start over the poisoning heap with the registry (as `threadsInitR`): the main
thread alone, from the empty memory, log and registry, the reads at `P` reading poison, `spawns`
as `LogHeap.spawns` and, for both heaps, as `ownFrames`. -/
def pThreadsInitR (P : List PRead) (setup : MG RPMem CallTarget) (spawns : Bool := true) :
    Cfg (StG RPMem) RPSh Event (TCtlG RPMem) Ret :=
  let s : StG RPMem :=
    { mem := { base := { mem := { mem := Mem.empty, poison := P }, spawns }, self := .root,
               ownFrames := spawns } }
  Cfg.init (shLens.get s) s (.init setup)

/-- The machine step at `RPMem`, as the main thread: as `pMachMain`, the compilation staged for
`pRunRWith`. -/
def pRMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG RPMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `RPMem` (`rstep` in a module that does not spawn), staged as
`pSeqStep`. -/
def pRSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG RPMem) : MG RPMem (TCtlG RPMem ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `RPMem` (`tstepR`'s), staged as `pMachThread`. -/
def pRMachThread (cfg : SemCfg) (m : Module) (t : Tid) (s : MState CallTarget CallFrame Ret) :
    MG RPMem (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- **One pool run over the poisoning heap with the registry** (`tprogR` over `PMem`, as the
interpreter's `runPoolRN` over `Mem`): `setup` run over the registry, so that it records the
kept globals' blocks (`WithReg.noteKept`), otherwise as `pRunWith`. -/
def pRunRWith (cfg : SemCfg) (m : Module) (setup : MG RPMem CallTarget) (po : POrc) (fuel : Nat)
    (P : List PRead) : PHaltG RPSh RPMem (TCtlG RPMem) :=
  (Exec.loop (poolStep (tprogR (H := PMem) cfg m) po) id (fun _ _ _ => ()) fuel #[] ()
      (0, pThreadsInitR P setup m.spawns)).1

/-- **One silent run over the poisoning heap with the registry** (`tprogR` over `PMem`, as
`pRunRWith`), a thread silenced at its UB as in `pRunSilWith`. -/
def pRunRSilWith (cfg : SemCfg) (m : Module) (setup : MG RPMem CallTarget) (po : POrc)
    (fuel ext : Nat) (P : List PRead) : SHaltG RPSh RPMem (TCtlG RPMem) :=
  (Exec.loop (LetterFirst.step (tprogR (H := PMem) cfg m) po (some ext)) id (fun _ _ _ => ()) fuel #[] ()
      (LetterFirst.State.init (pThreadsInitR P setup m.spawns))).1

/-- **The silent run over the registry with its moves' spans** (`silSpanTap`):
`pRunRSilWith`'s run (`pRunRSilSpansWith_fst`) and each thread's latest move. -/
def pRunRSilSpansWith (cfg : SemCfg) (m : Module) (setup : MG RPMem CallTarget) (po : POrc)
    (fuel ext : Nat) (P : List PRead) : SHaltG RPSh RPMem (TCtlG RPMem) × MoveSpans :=
  Exec.loop (LetterFirst.step (tprogR (H := PMem) cfg m) po (some ext)) id (silSpanTap po) fuel #[] []
    (LetterFirst.State.init (pThreadsInitR P setup m.spawns))

theorem pRunRSilSpansWith_fst (cfg : SemCfg) (m : Module) (setup : MG RPMem CallTarget)
    (po : POrc) (fuel ext : Nat) (P : List PRead) :
    (pRunRSilSpansWith cfg m setup po fuel ext P).1 = pRunRSilWith cfg m setup po fuel ext P :=
  loop_fst_tap _ _ _ _ _ _ _ _

/-- **A silent run of `main`'s threads that finishes within its fuel** is a run with silenced
threads (`LetterFirst.End.Inv`, `LetterFirst.End.Inv.run`), the runs letter-first judges, of the pool program
`tprogG` over the poisoning heap from the start that holds the poisoned reads `P`: each silenced
thread makes no move after its UB, and what the run reports is the end of a truncating run whose
trace is a prefix of its log (`LetterFirst.End.Inv.sound`). With a first fault and a model of runs over
`Ev Event LogEv` that accepts its log, it is a letter-first report of that program
(`LetterFirst.End.Inv.reports`). It is no run of `tprogG` at `GMem pick`, the program the bindings judge
(module doc, *What a run is tied to*). -/
theorem pRunSilWith_done (cfg : SemCfg) (m : Module) (setup : MG PMem CallTarget)
    (po : POrc) (fuel ext : Nat) (P : List PRead) {out : Array (Ev Event LogEv)}
    {e : LetterFirst.End (StG PMem) LogSh Outcome Event (TCtlG PMem) Ret}
    (h : pRunSilWith cfg m setup po fuel ext P = .done out e) :
    e.Inv (tprogG (H := PMem) cfg m) po (pThreadsInit P setup m.spawns) out.toList :=
  LetterFirst.run_sound _ _ _ (silLoop_done _ _ _ _ fuel h)

/-- **A silent run of `main`'s threads over the registry that finishes within its fuel** is a run
with silenced threads of the pool program `tprogR` over the poisoning heap from the start that
holds the poisoned reads `P` and the empty registry (`LetterFirst.End.Inv`, as `pRunSilWith_done`): the run
`--race-rule` takes in a module that spawns (`ruleRunRWith`). -/
theorem pRunRSilWith_done (cfg : SemCfg) (m : Module) (setup : MG RPMem CallTarget)
    (po : POrc) (fuel ext : Nat) (P : List PRead) {out : Array (Ev Event LogEv)}
    {e : LetterFirst.End (StG RPMem) RPSh Outcome Event (TCtlG RPMem) Ret}
    (h : pRunRSilWith cfg m setup po fuel ext P = .done out e) :
    e.Inv (tprogR (H := PMem) cfg m) po (pThreadsInitR P setup m.spawns)
      out.toList :=
  LetterFirst.run_sound _ _ _ (silLoop_done _ _ _ _ fuel h)

/-- The verdict of a halted run: its end's (`ruleVerdict`), `timeout` when the fuel ran out,
`stuck` when a step diverged. -/
def PHaltG.verdict {μ H C : Type} : PHaltG μ H C → String × Nat × String
  | .done _ r => ruleVerdict r
  | .outOfFuel .. => ("timeout", 0, "")
  | .stuck _ => ("stuck", 0, "")

/-- One run of `main` (`f`) of `m` under schedule seed `N`, the loads at `P` poisoned, over the
registry in a module that spawns (`pRunRWith`, as the interpreter's record), over the poisoning
heap alone otherwise (`pRunWith`): its end and its events. -/
def pRun (m : Module) (f : FnId) (N fuel : Nat) (P : List PRead) :
    (String × Nat × String) × List (Ev Event LogEv) :=
  if m.spawns then
    let h := pRunRWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel P
    (h.verdict, h.evs.toList)
  else
    let h := pRunWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel P
    (h.verdict, h.evs.toList)

/-- One silent run of `main` (`f`) of `m` under schedule seed `N`, the loads at `P` poisoned, over
the registry in a module that spawns (`pRunRSilWith`), over the poisoning heap alone otherwise
(`pRunSilWith`): its end as recorded and its whole log, as the rule judges it. -/
def pRunSil (m : Module) (f : FnId) (N fuel : Nat) (P : List PRead) :
    (String × Nat × String) × List (Ev Event LogEv) :=
  if m.spawns then
    let r := (pRunRSilWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel ruleExtension P).rrun
    (r.record.verdict, r.log.toList)
  else
    let r := (pRunSilWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel ruleExtension P).rrun
    (r.record.verdict, r.log.toList)

/-- The standard output of a run's events. -/
def pStdout (evs : List (Ev Event LogEv)) : String :=
  String.ofList ((poolStdout evs.toArray).toList.map fun b => Char.ofNat b.toNat)

/-- **A run under the rule, in full**, over the heap `H` whose shared part is `μ`, its threads'
controls `C`: its summary, and the last run taken with its accesses (`none` when no run was
taken). -/
structure RuleResG (μ H C : Type) where
  /-- The summary. -/
  out : RuleOut
  /-- The last run, and its accesses with their clocks (`ruleAccs`). -/
  last : Option (PHaltG μ H C × List RAcc) := none

/-- A run under the rule over the poisoning heap, its threads' controls `C`, in full. -/
abbrev RuleResC (C : Type) := RuleResG LogSh PMem C

/-- A run of `main`'s threads under the rule, in full. -/
abbrev RuleRes := RuleResC (TCtlG PMem)

/-- A run of `main`'s threads under the rule over the registry, in full. -/
abbrev RuleResR := RuleResG RPSh RPMem (TCtlG RPMem)

/-- **Whether reading `r` drops the event `e` at position `n` of a run's events**, the silenced
threads' faulting moves at `spans`: a memory access of such a move, each one when `r` drops the
accesses of a move UB whatever its oracle (`acc = false`; the sampler reads every faulting move as
one, not deciding `UBAlways`), its writes and updates when `r` drops a faulting move's writes
(`wr = false`). -/
def ruleDrops (r : Reading) (spans : List (Nat × Nat)) (n : Nat) (e : Ev Event LogEv) : Bool :=
  match e.2 with
  | .mem lab => spans.any (fun (a, b) => a ≤ n && n < b) && (!r.acc || (!r.wr && lab.isW))
  | _ => false

/-- **The accesses of a run without the events `drop` drops**, with their clocks, oldest first
(`ruleAccs`): each dropped access keeps its position, so the poisoned reads keep naming the run's
positions, and acts on no clock. -/
def ruleAccsR (P : List PRead) (drop : Nat → Ev Event LogEv → Bool)
    (evs : List (Ev Event LogEv)) : List RAcc :=
  let noSrc : Nat → AccLoc → Bool := fun pos x => P.contains (pos, x)
  let s := evs.zipIdx.foldl (fun (s : HbRun AccMode AccLoc (List Byte) Empty) (e, n) =>
    if drop n e then { s with pos := s.pos + 1 } else HbRun.step logHb noSrc s e) {}
  s.accs.reverse

/-- **Whether a run's faulting moves logged a memory access**, which a reading may drop. -/
def RRun.faultAccess {μ H C : Type} (r : RRun μ H C) : Bool :=
  r.spans.any fun (a, b) => (r.log.extract a b).any fun e => match e.2 with
    | .mem _ => true
    | _ => false

/-- **How many of a run's faulting moves logged a memory access** (`RRun.faultAccess`): with two
or more, the readings may mix (`ruleFixReadings`). -/
def RRun.faultMoves {μ H C : Type} (r : RRun μ H C) : Nat :=
  (r.spans.filter fun (a, b) => (r.log.extract a b).any fun e => match e.2 with
    | .mem _ => true
    | _ => false).length

/-- **The rule's fixpoint over the runs `run P`** (`P` the poisoned log positions): from no
poisoned read, poison the run's racing reads and run again until they are the run's racing reads,
at most `rounds` times. The racing reads are read off the run's whole log (`RRun.log`), under
reading `rd` without what it drops of the faulting moves (`ruleAccsR`), the verdict, its message
and the standard output off the run as recorded (`RRun.record`): for a silent run, up to its first
fault. A run that stops at a read to poison that the heap cannot poison (`pAccess`) ends the search
with its `unsupported`, not a fixpoint: the request is not logged, so poisoning again would not
reach it. -/
def ruleFix {μ H C : Type} (run : List PRead → RRun μ H C) (rounds : Nat := 6)
    (rd : Reading := .whole) : RuleResG μ H C :=
  go rounds [] 0 false false 0 none
where
  /-- Run with `P` poisoned, `k` runs taken so far, `cut` whether one was cut (`RRun.cut`), `fa`
  whether a faulting move logged an access (`RRun.faultAccess`), `fm` the most such moves of one
  run (`RRun.faultMoves`), the last one `last`. -/
  go : Nat → List PRead → Nat → Bool → Bool → Nat → Option (PHaltG μ H C × List RAcc) →
      RuleResG μ H C
  | 0, P, k, cut, fa, fm, last =>
    { out := { verdict := "nofixpoint", poison := P.map (·.1), poisonReads := P, rounds := k,
               extensionCut := cut, faultAccess := fa, faultMoves := fm },
      last }
  | n + 1, P, k, cut, fa, fm, _ =>
    let r := run P
    let cut := cut || r.cut
    let fa := fa || r.faultAccess
    let fm := max fm r.faultMoves
    let h := r.record
    let (v, c, d) := h.verdict
    let as := if rd == .whole then ruleAccs P r.log.toList
      else ruleAccsR P (ruleDrops rd r.spans) r.log.toList
    let R := ruleRacy as
    let loads : List PRead := R.filterMap fun p => (as.find? (·.pos == p)).bind fun a =>
      match a.lab with
      | .rd _ x _ => some (p, x)
      | _ => none
    let other := R.filter fun p => !loads.any (·.1 == p)
    if loads == P || (v == "unsupported" && d.startsWith pUnpoisonable) then
      { out := { verdict := v, value := c, stdout := pStdout h.evs.toList, detail := d,
                 poison := P.map (·.1), poisonReads := P, racyOther := other, rounds := k + 1,
                 fixed := loads == P && other.isEmpty, silenced := r.silenced,
                 extensionCut := cut, faultAccess := fa, faultMoves := fm },
        last := some (h, as) }
    else go n loads (k + 1) cut fa fm (some (h, as))

/-- The name of a sampled reading. -/
def readingName (r : Reading) : String :=
  if r.wr && r.acc then "whole" else if r.acc then "without its writes" else "without its accesses"

/-- The name of the readings the sampler does not sample: those that judge two faulting moves of a
run differently (`ruleFixReadings`). -/
def readingMixName : String := "mixed across faulting moves"

/-- **The rule's verdict exact over the readings of a faulting move** (module doc, docs: readings of
LangRef, "What a faulting instruction keeps"): the fixpoint over the whole log (`ruleFix`); when a
round's faulting move logged a memory access (`RuleOut.faultAccess`), the fixpoint under the reading
that drops the faulting moves' writes and under the one that drops their accesses too (the sampler's
form of the two readings that drop the accesses of a move UB whatever its oracle). When every
reading's outcome is UB, or all are the same outcome, the verdict stands; otherwise it is
`readingsdiffer`, no claim. Without such an access every reading's fixpoint is the whole log's,
round for round, and none is run.

When one of the runs taken has two or more faulting moves that logged a memory access
(`RuleOut.faultMoves`), the verdict is `readingsdiffer` too, whatever the sampled readings say, with
the mixture listed as not sampled (`readingMixName`): a reading judges a move UB whatever its
oracle by its events without its accesses and another faulting move by its events whole or without
its writes, so with two such moves it can poison other reads than every sampled reading, and its
fixpoint can be another run, defined where the sampled ones are UB (`LLVM2Lean/Tests/IR/Concurrency/
RuleReadings.lean`, `mixed`). -/
def ruleFixReadings {μ H C : Type} (run : List PRead → RRun μ H C) (rounds : Nat := 6) :
    RuleResG μ H C :=
  let w := ruleFix run rounds
  if !w.out.faultAccess then w else
  let os := [Reading.whole, ⟨false, true⟩, Reading.unexec].map fun rd =>
    (rd, if rd == .whole then w.out else (ruleFix run rounds rd).out)
  let agree (o : RuleOut) : Bool := (w.out.verdict == "ub" && o.verdict == "ub") ||
    (o.verdict == w.out.verdict && o.value == w.out.value && o.stdout == w.out.stdout)
  let rs := os.map fun (rd, o) => (readingName rd, o.verdict)
  let fm := os.foldl (fun m (_, o) => max m o.faultMoves) 0
  if 2 ≤ fm then
    { w with out := { w.out with verdict := "readingsdiffer", faultMoves := fm,
                                 readings := rs ++ [(readingMixName, "not sampled")] } }
  else if os.all (agree ·.2) then { w with out := { w.out with readings := rs } }
  else { w with out := { w.out with verdict := "readingsdiffer", readings := rs } }

/-- **A run of `setup` under the rule** over the poisoning heap, configuration `cfg`, pool oracle
`po` (`ruleFixReadings` over the silent runs `pRunSilWith`, with their faulting moves'
spans, `pRunSilSpansWith`: a thread silenced at its UB, the others going on). -/
def ruleRunWith (cfg : SemCfg) (m : Module) (setup : MG PMem CallTarget) (po : POrc)
    (fuel : Nat := 200000) (rounds : Nat := 6) (ext : Nat := ruleExtension) : RuleRes :=
  ruleFixReadings (fun P =>
    let (h, sp) := pRunSilSpansWith cfg m setup po fuel ext P
    h.rrunSpans sp) rounds

/-- **A run of `setup` under the rule over the registry** (`ruleFixReadings` over the silent runs
`pRunRSilWith`, each finished one a run with silenced threads, `pRunRSilWith_done`, with their
faulting moves' spans, `pRunRSilSpansWith`): a module that spawns, whose record runs over the
registry. -/
def ruleRunRWith (cfg : SemCfg) (m : Module) (setup : MG RPMem CallTarget) (po : POrc)
    (fuel : Nat := 200000) (rounds : Nat := 6) (ext : Nat := ruleExtension) : RuleResR :=
  ruleFixReadings (fun P =>
    let (h, sp) := pRunRSilSpansWith cfg m setup po fuel ext P
    h.rrunSpans sp) rounds

/-- **A run of `main` of `m` under the rule**, schedule seed `N`, the reference configuration,
from `entrySetup`: over the registry in a module that spawns (`ruleRunRWith`), over the poisoning
heap alone otherwise (`ruleRunWith`), as the interpreter's record. -/
def ruleRun (m : Module) (f : FnId) (N : Nat) (fuel : Nat := 200000) (rounds : Nat := 6)
    (ext : Nat := ruleExtension) : RuleOut :=
  if m.spawns then (ruleRunRWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel rounds ext).out
  else (ruleRunWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel rounds ext).out

end LLVM2Lean.IR
