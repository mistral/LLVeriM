import LLVM2Lean.Tests.IR.Concurrency.LogHeap
import LLVM2Lean.IR.Concurrency.Bind.Lawful

/-!
# Tests of the guessing heap and of the LLVM bindings (`IR/Concurrency/Bind/{Req,Guess,Lawful}`)

The difftest's threaded programs run in the pool over the guessing heap (`tprogG` at
`GMem pickSC`), whose reads take the sequentially consistent choices (`pickSC`): each runs its
threads and ends `unsupported` at its `printf` (the heap is not whole), and its log, one access per
byte, is judged by the race judgement (`scRaces`, through `toLogEv`) as the logging heap's is
(`IR/Concurrency/LogHeap.lean`): `race_counter` racy, with four racing byte pairs per racing pair of
`i32` accesses, `mutex_counter` and `create_join` race free. The bridge (`tprogG_greaches`) and the
answer of a lawful binding (`LlvmOk.answer` with `llvmSC_ok`, `llvmRC11_ok`) are instantiated on
`race_counter`'s module; the SC and RC11 bindings are lawful, in order and as a whole. RC11 is
taken with LangRef's release sequence (`RC11.rs20`: only read-modify-writes of the same bytes
continue it, `LangRef c46feed:4260-4266`), not C++11's (`RC11.rs11`), which continues through the
releasing thread's later writes, of any extent, and so reports fewer races than LangRef. The
bindings' requests: labels, answers and the sequential memory on an `i32` update. An `unordered`
load or store in a module that spawns is `unsupported` over the guessing heap (`gOrdered`), and
runs in a module that does not when the heap is told so (`gThreadsInit`'s `spawns`). Allocation
reads only the thread's own counters (`allocN`); block ids and the activation mark are per thread
(`markRun`), and a thread makes at most `blockRadix - 1` blocks, so its mark never reaches another
thread's code; a load racing a lifetime's end reads poison when the end comes first
(`lifetimeRace`). A `writable` argument's store-back stores back what its load returns, a store of
another thread joined before the call included (`storeBackJoin`), and its load and its store each
race with an unordered store of another thread (`storeBackRace`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.Guess

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc)
open LLVM2Lean.Tests.IR.Concurrency.LogHeap

/-! ## Requests and memories -/

/-- A byte with value `v`. -/
def b8 (v : BitVec 8) : Byte := .bits v 0

/-- The location of an `i32` at offset 8 of block 3. -/
def x4 : AccLoc := { blk := 3, off := 8, size := 4 }

/-- An `i32` exchange of `[5, 0, 0, 0]`, `seq_cst`, in group 7. -/
def xchg : BReq (List Byte) := .upd (.atom .seqCst .system) (.atom .seqCst .system) 7 x4
  (fun _ => some [b8 5, b8 0, b8 0, b8 0])

-- The sequential memory: poison at first, the exchange answers the old bytes and writes the new.
#guard ((srun xchg SMem.init).toOption.map (·.1)) == some (List.replicate 4 Byte.poison)
#guard ((srun xchg SMem.init).toOption.map fun r => r.2.read x4) ==
  some [b8 5, b8 0, b8 0, b8 0]
-- The guessing memory answers its choice, and logs one update per byte.
/-- A choice for the exchange: the bytes of `1` read from the write of key `3`, keys `9`. -/
def xc : xchg.Ch := ([(b8 1, some 3), (b8 0, some 3), (b8 0, some 3), (b8 0, some 3)], [9, 9, 9, 9])

#guard xchg.gans xc == [b8 1, b8 0, b8 0, b8 0]
#guard (xchg.accs xc).length == 4
-- Its labels: four byte updates in group 7.
#guard (xchg.qlab (O := Empty) [b8 1, b8 0, b8 0, b8 0]).map Lab.mode? ==
  (List.range 4).map fun i => some { md := .atom .seqCst .system, grp := 7, acc := x4, idx := i }
-- A `cmpxchg` that does not write is a read at its failure mode.
#guard (BReq.upd (AccMode.atom .seqCst .system) (.atom .acquire .system) 7 x4 (fun _ => none)).qlab
  (O := Empty) [b8 1, b8 0, b8 0, b8 0] |>.all fun l => l.isR && !l.isW

/-- Label fidelity on the exchange, as the theorem gives it. -/
example (c : xchg.Ch) :
    (xchg.accs c).map
        (fun a => ((Concurrency.Access.lab a : Lab AMd ByteLoc Byte Empty).mapMd Prod.fst)) =
      xchg.qlab (xchg.gans c) := accs_lab xchg c

/-! ## Programs over the guessing heap -/

/-- A guessing-heap access as the race judgement reads it: a one-byte access. -/
def toLogEv : BAcc → LogEv
  | .read c v a => .rd a.1.md { blk := c.1, off := c.2, size := 1 } [v]
  | .write c v a => .wr a.1.md { blk := c.1, off := c.2, size := 1 } [v]
  | .update c vr vw a => .upd a.1.md { blk := c.1, off := c.2, size := 1 } [vr] [vw]
  | .fence a => .fence a.1.md

/-- The pool events the race judgement reads (accesses, spawns, joins), as the logging heap's. -/
def toLogLog (l : List (Ev Event BAcc)) : List (Ev Event LogEv) :=
  l.filterMap fun (t, e) => match e with
    | .mem a => some (t, .mem (toLogEv a))
    | .spawn u => some (t, .spawn u)
    | .join u => some (t, .join u)
    | _ => none

/-! The compiler specialises the thread step at `GMem pick` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `GMem pick`, as the main thread (compilation staged). -/
def gMachMain (pick : Pick) (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pick) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pick` (compilation staged). -/
def gSeqStep (pick : Pick) (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pick)) :
    MG (GMem pick) (TCtlG (GMem pick) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pick` (compilation staged). -/
def gMachThread (pick : Pick) (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pick) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- The machine step at `GMem pickSC`, as the main thread (compilation staged). -/
def scMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSC) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pickSC` (compilation staged). -/
def scSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pickSC)) :
    MG (GMem pickSC) (TCtlG (GMem pickSC) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pickSC` (compilation staged). -/
def scMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSC) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- Run `main` of `src` over the guessing heap with the sequentially consistent choices under
`sched`: its end, the number of byte accesses logged, and the number of racing byte pairs. -/
def runG (src : String) (sched : Nat → Nat := fun _ => 0) (pick : Pick := pickSC) :
    String × Nat × Nat :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", 0, 0)
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pick) {} m) (porc sched)
        (gThreadsInit pick (entrySetup m f [])) with
    | .ret l (r, _) =>
      (match r with
        | .error (_, .err (.unsupported w)) =>
          if w.startsWith "printf" then "unsupported printf" else describeEnd r
        | _ => describeEnd r, (l.filter fun e => e.2 matches .mem _).length,
        (scRaces (toLogLog l)).length)
    | .div _ => ("diverges", 0, 0)

-- Each program prints its result: `printf` is `unsupported` over the guessing heap (it reads and
-- writes the memory as a whole), so each run ends there, after its threads ran and were joined.
-- `race_counter`: more accesses than the logging heap logs (one per byte), and four racing byte
-- pairs for each racing pair of `i32` accesses the logging heap finds on the counter.
#guard let r := runG raceO0
  r.1 == "unsupported printf" && (runLog raceO0).2.1 < r.2.1 && r.2.2 == 4 * (runLog raceO0).2.2
#guard let r := runG raceO2 (fun _ => 1); r.1 == "unsupported printf" && 0 < r.2.2
-- `create_join`: race free. `mutex_counter` ends `unsupported` at `main`'s `pthread_mutex_init`,
-- its first call on the mutex: the guessing heap's thread part cannot tell whether another thread
-- initialised it (`instHeapRegGThread`, the registry of initialised objects).
#guard runG mutexO0 (fun n => n) == ("error in 0", 140, 0)
#guard let r := runG createJoinO0; r.1 == "unsupported printf" && r.2.2 == 0

/-- `src` without its `printf` calls (whose results the programs do not use): its result is `main`'s
return value, so its runs over the guessing heap end. -/
def noPrintf (src : String) : String :=
  "\n".intercalate ((src.splitOn "\n").filter fun l =>
    (l.splitOn "= call i32 (ptr, ...) @printf(").length == 1)

-- Without `printf`, the runs end as over the logging heap, with the same race verdicts: four
-- racing byte pairs per racing `i32` pair on `race_counter`'s counter, none on the others; but
-- `mutex_counter`, which ends at its first mutex call over the guessing heap (above) and exits `0`
-- over the logging heap, whose thread part keeps no registry and takes the words at face value.
#guard let r := runG (noPrintf raceO0); let s := runLog (noPrintf raceO0)
  r.1 == s.1 && r.2.2 == 4 * s.2.2 && 0 < r.2.2
#guard let r := runG (noPrintf raceO2) (fun n => n); let s := runLog (noPrintf raceO2) (fun n => n)
  r.1 == s.1 && r.2.2 == 4 * s.2.2
#guard runG (noPrintf mutexO0) (fun n => n) == ("error in 0", 140, 0) &&
  (runLog (noPrintf mutexO0) (fun n => n)).1 == "exit 0"
#guard let r := runG (noPrintf createJoinO0)
  r.1 == (runLog (noPrintf createJoinO0)).1 && r.2.2 == 0

/-! ## `unordered` accesses in a module that spawns

The models give every atomic access `monotonic`'s coherence, which `unordered` lacks, so the
guessing heap answers `unsupported` for an `unordered` load or store in a run that may have more
than one thread (`gOrdered`): told the module's `Module.spawns`, it refuses them in a module that
spawns, and runs them in one that does not; by default it refuses them. -/

/-- A module with a global `@g` and the thread library. -/
def unordHdr : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 0, align 4
"

/-- `main` loads `@g` `unordered` while the thread it created stores to it. -/
def unordLoadSrc : String := unordHdr ++ "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @w(ptr %p) {
entry:
  store atomic i32 7, ptr @g seq_cst, align 4
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %v = load atomic i32, ptr @g unordered, align 4
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 0
}
"

/-- The thread stores to `@g` `unordered` while `main` loads it. -/
def unordStoreSrc : String := unordHdr ++ "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @w(ptr %p) {
entry:
  store atomic i32 7, ptr @g unordered, align 4
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %v = load atomic i32, ptr @g seq_cst, align 4
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 0
}
"

/-- One thread: `main` stores `5` to `@g` and loads it, both `unordered`, and has UB
(`unreachable`) unless it read `k`. -/
def unordOneSrc (k : Nat) : String := unordHdr ++ s!"
define i32 @main() \{
entry:
  store atomic i32 5, ptr @g unordered, align 4
  %v = load atomic i32, ptr @g unordered, align 4
  %c = icmp eq i32 %v, {k}
  br i1 %c, label %ok, label %bad
ok:
  ret i32 0
bad:
  unreachable
}
"

/-- Run `main` of `src` over the guessing heap with the sequentially consistent choices, told
whether the module spawns (`spawns?`, `none`: the default): its end, with the message of an
`unsupported` one. -/
def runU (src : String) (spawns? : Option Bool := none) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    let k₀ := match spawns? with
      | some b => gThreadsInit pickSC (entrySetup m f []) (if b then m.spawns else false)
      | none => gThreadsInit pickSC (entrySetup m f [])
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) (porc fun _ => 0) k₀ with
    | .ret _ (r, _) =>
      match r with
      | .error (_, .err (.unsupported w)) => s!"unsupported {w}"
      | _ => describeEnd r
    | .div _ => "diverges"

/-- The guard's answer, the logging and poisoning heaps' (`CReq.unorderedMsg`). -/
def unordMsg : String := s!"unsupported {CReq.unorderedMsg}"

-- A module that spawns: its `unordered` load, or its thread's `unordered` store, is refused.
#guard runU unordLoadSrc (some true) == unordMsg
#guard runU unordStoreSrc (some true) == unordMsg
#guard runU unordLoadSrc == unordMsg
-- One thread: told the module does not spawn, the heap runs its `unordered` accesses: the load
-- reads the store's `5` (the run stops; reading anything else would reach `unreachable`, an
-- error); by default it refuses them.
#guard (elaborateText (unordOneSrc 5)).toOption.map Module.spawns == some false
#guard runU (unordOneSrc 5) (some true) == "stop"
#guard runU (unordOneSrc 6) (some true) == "error in 0"
#guard runU (unordOneSrc 5) == unordMsg

/-- How a run of `main` over the guessing heap with the sequentially consistent choices ended, by
kind, as `endKind` says over the logging heap (`LLVM2Lean/Tests/IR/Concurrency/LogHeap.lean`). -/
def endKindG (src : String) : String :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"error: {e}"
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) (porc fun _ => 0)
        (gThreadsInit pickSC (entrySetup m f []) m.spawns) with
    | .ret _ (.error (_, .err (.ub _)), _) => "ub"
    | .ret _ (.error (_, .err (.unsupported _)), _) => "unsupported"
    | .ret _ (r, _) => describeEnd r
    | .div _ => "diverges"

-- An `unordered` load in a module that spawns, as on the logging heap: through poison, UB,
-- whatever the ordering (the refusal applies only to an access that would go ahead, `gOrdered`);
-- through `@g`, refused.
#guard endKindG (unorderedLoad "poison") == "ub"
#guard endKindG (unorderedLoad "@g") == "unsupported"

/-! ## The bridge and the bindings on a program -/

/-- `race_counter` at `-O0`, elaborated. -/
def raceMod : Module := (elaborateText raceO0).toOption.getD default

-- The text elaborates and passes the checker, so `raceMod` is the program, not the empty default.
#guard (elaborateText raceO0 >>= Module.wf).toOption.isSome

/-- **The bridge on `race_counter`**: every log of its pool runs over the guessing heap, under any
choices, is one the SC binding's guessing memory reaches. -/
example (pick : Pick) {po : POrc}
    {k₀ k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    {L : BLog Event} (h : Reach (tprogG (H := GMem pick) {} raceMod) po k₀ L k) :
    (llvmSC (O := Empty) (fun _ => none)).GReaches L () :=
  tprogG_greaches pick {} raceMod h

/-- **The SC binding is lawful, in order and as a whole** (`llvmSC_ok`). -/
example : (llvmSC (O := Empty) (fun _ : Event => none)).Lawful ∧
    (llvmSC (O := Empty) (fun _ : Event => none)).LawfulW :=
  ⟨llvmSC_lawful _, llvmSC_lawfulW _⟩

/-- **So is the RC11 binding**, with LangRef's release sequence. -/
example : (llvmRC11 (O := Empty) RC11.rs20 (fun _ : Event => none)).Lawful ∧
    (llvmRC11 (O := Empty) RC11.rs20 (fun _ : Event => none)).LawfulW :=
  ⟨llvmRC11_lawful RC11.rs20_loops _, llvmRC11_lawfulW RC11.rs20_loops _⟩

/-- **On `race_counter`, under SC**: after a `pre`-consistent log of a pool run over the guessing
heap, every request of a running thread has an answer, which keeps the log `pre`-consistent. -/
example (pick : Pick) {po : POrc}
    {k₀ k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    {L : BLog Event} (h : Reach (tprogG (H := GMem pick) {} raceMod) po k₀ L k)
    (hP : (llvmSC (O := Empty) (fun _ => none)).Pre L) (t : Tid)
    (hJ : (llvmSC (O := Empty) (fun _ => none)).NotJoined L t) {β : Type} (q : BReq β) :
    ∃ c, (llvmSC (O := Empty) (fun _ => none)).choose L t q c ∧
      (llvmSC (O := Empty) (fun _ => none)).Pre (L ++ tagAccs t (q.accs c)) :=
  llvmSC_ok.answer pick {} raceMod h hP t hJ q

/-- **And under RC11** (LangRef's release sequence). -/
example (pick : Pick) {po : POrc}
    {k₀ k : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}
    {L : BLog Event} (h : Reach (tprogG (H := GMem pick) {} raceMod) po k₀ L k)
    (hP : (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).Pre L) (t : Tid)
    (hJ : (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).NotJoined L t) {β : Type}
    (q : BReq β) :
    ∃ c, (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).choose L t q c ∧
      (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).Pre (L ++ tagAccs t (q.accs c)) :=
  (llvmRC11_ok RC11.rs20_loops).answer pick {} raceMod h hP t hJ q

/-- The SC and RC11 models are truncation-exact, so `LlvmOk`'s last field holds for them. -/
example :
    (llvmSCModel (O := Empty)).TruncExact ∧ (llvmRC11Model (O := Empty) RC11.rs20).TruncExact :=
  ⟨llvmSC_truncExact, llvmRC11_truncExact _⟩

/-! ## The picks read the log alone -/

/-- A log: a plain write of four bytes at `x4`, then a plain write of one of them. -/
def log2 : List BOp :=
  [.write .na 0 x4 [b8 1, b8 2, b8 3, b8 4] [0, 0, 0, 0],
    .write .na 1 { blk := 3, off := 9, size := 1 } [b8 7] [5]]

-- `pickSC` takes each byte from the last write of it in the log, with that write's key; a byte no
-- write wrote is poison, its initial value, read from no write.
#guard lastByte log2 (3, 9) == b8 7
#guard scChoices log2 x4 == [(b8 1, some 0), (b8 7, some 5), (b8 3, some 0), (b8 4, some 0)]
#guard (show List IR.BCh from pickSC (.read .na 2 x4) 5 []) ==
  List.replicate 4 (Byte.poison, none)
#guard (show List Nat from pickSC (.write .na 2 x4 []) 0 log2) == [2, 2, 2, 2]

-- The blind pick decodes the answer alone; `pickSCO` takes `pickSC`'s choice at answer `0` and
-- the decoding of `n` at `n + 1`.
#guard (show List Nat from
  pickO (.write .na 0 x4 []) (Drawn.code ([1, 2, 3, 4] : List Nat)) []) == [1, 2, 3, 4]
#guard (show List IR.BCh from pickSCO (.read .na 2 x4) 0 log2) == scChoices log2 x4
#guard (show List IR.BCh from pickSCO (.read .na 2 x4) (Drawn.code [(b8 1, some 0)] + 1) log2) ==
  [(b8 1, some 0)]

/-- Both picks the bridge covers are redrawable. -/
example : Pick.Redraw pickO ∧ Pick.Redraw pickSCO := ⟨pickO_redraw, pickSCO_redraw⟩

-- Over `pickSCO` at the all-zero internal oracle, the runs are `pickSC`'s, move for move.
#guard runG raceO0 (pick := pickSCO) == runG raceO0
#guard runG (noPrintf mutexO0) (fun n => n) (pick := pickSCO) ==
  runG (noPrintf mutexO0) (fun n => n)
#guard runG (noPrintf createJoinO0) (pick := pickSCO) == runG (noPrintf createJoinO0)


/-! ## Allocation that scans nothing (`GThread.alloc`, `gPlace`)

An allocation reads the thread's bump pointer and its count of blocks (`nblk`), and appends one
record to the thread's: it reads no alive range, no other block and no other thread's count, so its
own work does not grow with the blocks made before it. The loop below runs the allocation alone
(not a whole run, whose log is a list), `n` times at the zero answer; with a scan of the blocks
made, its cost would grow as `n ^ 2`. -/

/-- `n` allocations of eight bytes by the main thread at the zero answer, from an empty part: the
last block and the part. -/
def allocN (n : Nat) : Except Outcome (Ptr × GThread pickSC) :=
  let _ : Who := Who.main
  (List.range n).foldlM (fun (_, g) _ => g.alloc 8 8 (.heap .malloc) .alive 0)
    (Ptr.null, ({ mem := Mem.empty } : GThread pickSC))

-- Fifty thousand allocations: each block at the main thread's bump pointer, in its arena, sixteen
-- bytes apart (`malloc`'s alignment); the last one's id gives back its fields.
#guard match allocN 50000 with
  | .ok (p, g) =>
    g.nblk == 50000 && g.ended.isEmpty &&
      g.bump == arenaBase 0 + 16 * 49999 + 8 &&
      (BlockId.fixed p.blk).addr.toNat == arenaBase 0 + 16 * 49999 &&
      BlockId.thread p.blk == 0 && BlockId.index p.blk == 49999
  | .error _ => false

-- Another thread's blocks start in its own arena, and at its own position: its code, index `0`.
#guard match (let _ : Who := Who.ofTid [0]
    (({ mem := Mem.empty } : GThread pickSC).alloc 8 8 (.heap .malloc) .alive 0)) with
  | .ok (p, _) => (BlockId.fixed p.blk).addr.toNat == arenaBase (Tid.enc [0]) &&
      BlockId.thread p.blk == Tid.enc [0] && BlockId.index p.blk == 0
  | .error _ => false

/-! ## Ids and the activation mark per thread (`blockPos`, `BlockId.since`)

The main thread makes two blocks, takes its mark, makes a third; thread `[0]`, starting from an
empty part (nothing is shared beside the log), makes one. A block is made since the mark when the mark's thread made it at an index from
the mark's on: the main thread's third block only. Thread `[0]`'s block, made after the mark, is
not: another thread's block counts as older (docs: threads and GPU launches, "A call's own allocas
across threads"). -/

/-- The main thread's part after two blocks, its mark, the main thread's third block, and thread
`[0]`'s block: the mark, the four blocks and thread `[0]`'s part. -/
def markRun : Except Outcome (Nat × List BlockId × GThread pickSC) := do
  let g₀ : GThread pickSC := { mem := Mem.empty }
  let (p₁, g₁) ← (let _ : Who := Who.main; g₀.alloc 8 8 (.heap .malloc) .alive 0)
  let (p₂, g₂) ← (let _ : Who := Who.main; g₁.alloc 8 8 (.heap .malloc) .alive 0)
  let (mark, g₂) ← (let _ : Who := Who.main; gOwn (.actMark false) g₂)
  let (p₃, _) ← (let _ : Who := Who.main; g₂.alloc 8 8 (.heap .malloc) .alive 0)
  let h₀ : GThread pickSC := { mem := Mem.empty }
  let (q, h₁) ← (let _ : Who := Who.ofTid [0]; h₀.alloc 8 8 (.heap .malloc) .alive 0)
  return (mark, [p₁.blk, p₂.blk, p₃.blk, q.blk], h₁)

#guard match markRun with
  | .ok (mark, bs, _) => bs.map (BlockId.since mark) == [false, false, true, false]
  | .error _ => false
-- A thread's reader decodes every block by its id, another thread's included (alive as far as it
-- knows); the null block is never made since a mark.
#guard match markRun with
  | .ok (mark, bs, r) => bs.all (fun b => (r.rd b).isSome) && !BlockId.since mark 0
  | .error _ => false
-- Ids differ across threads at one index: `[0]`'s first block is not the main thread's.
#guard match markRun with
  | .ok (_, bs, _) => bs[3]? != bs[0]?
  | .error _ => false

-- A drawn address that passes the static part is taken as it is, the bump pointer unchanged.
#guard match (let _ : Who := Who.main
    (({ mem := Mem.empty } : GThread pickSC).alloc 8 8 (.heap .malloc) .alive 4096)) with
  | .ok (p, g) => (BlockId.fixed p.blk).addr.toNat == 4096 && g.bump == 0
  | .error _ => false

-- A thread that made `blockRadix - 1` blocks makes no more (`unsupported`): its next index, which
-- its activation mark encodes, stays below `blockRadix`.
#guard match (let _ : Who := Who.main
    (({ mem := Mem.empty, nblk := blockRadix - 1 } : GThread pickSC).alloc 8 8 (.heap .malloc)
      .alive 0)) with
  | .error (.unsupported _) => true
  | _ => false
/-- The first block of thread code `1`: eight bytes of `malloc` at the start of its arena. -/
def firstOf1 : BlockId :=
  BlockId.ofFixed (blockPos 1 0)
    { size := 8, align := 8, addr := .ofNat 64 (arenaBase 1), kind := .heap .malloc }

-- The block before it is made, and the mark after it is still the main thread's, so the first
-- block of thread code `1` is not made since it.
#guard match (let _ : Who := Who.main
    (({ mem := Mem.empty, nblk := blockRadix - 2 } : GThread pickSC).alloc 8 8 (.heap .malloc)
      .alive 0)) with
  | .ok (p, g) =>
    BlockId.index p.blk == blockRadix - 2 &&
      (match (let _ : Who := Who.main; gOwn (pick := pickSC) (.actMark false) g) with
        | .ok (mark, _) => mark / blockRadix == 0 && !BlockId.since mark firstOf1
        | .error _ => false)
  | .error _ => false

-- A block whose address space does not fit the id's code is `unsupported` (a size or alignment
-- of `2 ^ 64` or more fails the placement first: `oom`).
#guard match (let _ : Who := Who.main
    (({ mem := Mem.empty } : GThread pickSC).alloc 8 8 .global .alive 0 (space := 2 ^ 64))) with
  | .error (.unsupported _) => true
  | _ => false

/-! ## A load racing a lifetime marker

The end of an object's lifetime is a plain write of poison over the block (`gLifetimeEnd`), and a
load of another thread unordered with the marker races with it whichever comes first (LangRef: a
load that races with a write reads `undef`, here poison). When the marker comes first the load is
of a dead object, which reads poison unless an alive block has taken its addresses (`Mem.reused`):
a step cannot see the other threads' placements, so over the guessing heap that load is
`unsupported` (`deadReadMsg`). Below, `main` publishes its `alloca` to a worker, ends its lifetime
without synchronising, then joins; the worker branches on the value it loads. The two schedules run
the two orders: in one the end comes first and the worker's load is `unsupported`, in the other the
worker reads `7` first; both report the race. -/

/-- The worker loads `main`'s `alloca` while `main` ends its lifetime. -/
def lifetimeRace : String := "
@g = global i32 0, align 4

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %x = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %x)
  store i32 7, ptr %x, align 4
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %x)
  call void @llvm.lifetime.end.p0(ptr %x)
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  %r = load i32, ptr @g, align 4
  ret i32 %r
}

define internal ptr @worker(ptr %p) {
entry:
  %v = load i32, ptr %p, align 4
  %b = icmp eq i32 %v, 7
  br i1 %b, label %seven, label %other
seven:
  store i32 1, ptr @g, align 4
  ret ptr null
other:
  store i32 2, ptr @g, align 4
  ret ptr null
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
"

/-- Run `main` of `src` over the guessing heap under `sched` with the sequentially consistent
choices: its end, with the rule broken for UB, and the number of racing byte pairs. -/
def runUB (src : String) (sched : Nat → Nat := fun _ => 0) : String × Nat :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", 0)
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) (porc sched)
        (gThreadsInit pickSC (entrySetup m f [])) with
    | .ret l (r, _) =>
      (match r with
        | .error (i, .err (.ub w)) => s!"ub in {i.enc}: {w}"
        | .error (i, .err (.unsupported w)) => s!"unsupported in {i.enc}: {w}"
        | _ => describeEnd r, (scRaces (toLogLog l)).length)
    | .div _ => ("diverges", 0)

-- One order: the end first, the worker's load of the dead block is `unsupported` (thread `[0]`,
-- code `1`). The other: the load first reads `7`, no UB. Both: the load races with the end's write.
#guard let rs := [runUB lifetimeRace (fun _ => 0), runUB lifetimeRace (fun _ => 1)]
  rs.any (·.1 == s!"unsupported in 1: {deadReadMsg}") && rs.any (·.1 == "exit 1") &&
    rs.all (0 < ·.2)

/-! ## The liveness events in the log (heap note §1.1, §1.3, §1.5)

An allocation logs its marker, a no-op `.na` fence naming its block (`markerLoc`); a frame's pop
writes the lifetime byte of each of its blocks dead, plain, and leaves its end byte live (a pop
frees nothing); `free` reads the block's end byte and writes it gone, releasing. Below, `main`
allocates a heap block, writes and frees it, then calls `@f`, whose `alloca` is ended by its
frame's pop. -/

/-- A heap block freed, and a callee's `alloca` ended by its frame's pop. -/
def endsSrc : String := "
declare ptr @malloc(i64)
declare void @free(ptr)

define void @f() {
entry:
  %x = alloca i32, align 4
  store i32 1, ptr %x, align 4
  ret void
}

define i32 @main() {
entry:
  %p = call ptr @malloc(i64 8)
  store i32 5, ptr %p, align 4
  call void @free(ptr %p)
  call void @f()
  ret i32 0
}
"

/-- Run `main` of `src` over the guessing heap with the sequentially consistent choices: its end
and its byte accesses. -/
def runAccs (src : String) : String × List BAcc :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => (s!"error: {e}", [])
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pickSC) {} m) (porc fun _ => 0)
        (gThreadsInit pickSC (entrySetup m f [])) with
    | .ret l (r, _) =>
      (describeEnd r, l.filterMap fun e => match e.2 with
        | .mem a => some a
        | _ => none)
    | .div _ => ("diverges", [])

/-- The blocks the markers among `as` name (`markOfLoc`). -/
def marksOf (as : List BAcc) : List BlockId :=
  as.filterMap fun
    | .fence a => markOfLoc a.1.md a.1.acc
    | _ => none

/-- The end writes among `as`: the block, the mode, and whether the value is gone (poison). -/
def endWritesOf (as : List BAcc) : List (BlockId × AccMode × Bool) :=
  as.filterMap fun
    | .write c v a =>
      if c.2 = recBase + 1 then some (c.1, a.1.md, decide (v = Byte.poison)) else none
    | _ => none

/-- The lifetime-byte writes among `as`: the block, the mode, and whether the value is dead
(poison). -/
def lifeWritesOf (as : List BAcc) : List (BlockId × AccMode × Bool) :=
  as.filterMap fun
    | .write c v a => if c.2 = recBase then some (c.1, a.1.md, decide (v = Byte.poison)) else none
    | _ => none

/-- Whether block `b` is a heap block, decoded from its id. -/
def isHeapBlk (b : BlockId) : Bool := match b.fixed.kind with
  | .heap _ => true
  | _ => false

-- The run ends; the heap block's end is written gone once, releasing; the callee's `alloca` is
-- marked, and its lifetime byte is written dead, plain, by its frame's pop, its end byte never.
#guard (runAccs endsSrc).1 == "stop"
#guard let es := endWritesOf (runAccs endsSrc).2
  (es.filter fun e => isHeapBlk e.1).map (·.2) == [(.atom .release .system, true)]
#guard let as := (runAccs endsSrc).2
  let st := (marksOf as).filter fun b => b.fixed.kind matches .stack
  st.length == 1 &&
    st.all fun b => (lifeWritesOf as).contains (b, .na, true) &&
      !(endWritesOf as).any (·.1 == b)

/-! ## A `writable` argument's store-back writes back what it loads

LangRef `writable`: the first `N` bytes "will be (non-atomically) loaded and stored back on entry to
the function". Below, `@q` starts at `1`; a thread stores `0` to it and `main` joins the thread,
then passes `@q` to a `writable dereferenceable(4)` parameter of `@g`, which only returns, then
divides `10` by `@q`. The store-back loads the thread's `0` and stores it back, so the division is
UB, over the logging heap, which holds the whole memory, and over the guessing heap, whose
store-back reads the bytes through the oracle and writes back exactly those. -/

/-- A thread stores `0` to `@q`, then `main` passes `@q` to a `writable` parameter and divides by
it. -/
def storeBackJoin : String := "
@q = global i32 1, align 4

define ptr @w(ptr %a) {
entry:
  store i32 0, ptr @q, align 4
  ret ptr null
}

define void @g(ptr writable dereferenceable(4) %p) {
entry:
  ret void
}

define i32 @main() {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %h = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  call void @g(ptr @q)
  %v = load i32, ptr @q, align 4
  %d = sdiv i32 10, %v
  ret i32 %d
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
"

-- The division by the `0` stored back is UB in `main` (code `0`), on both heaps, and the run has no
-- race: the store-back comes after the join. A thread that stores `2` makes `main` return `10 / 2`
-- on both: the store-back stores back the thread's `2`, not `main`'s initialiser.
#guard endKind storeBackJoin == "ub"
#guard let r := runUB storeBackJoin; r.1.startsWith "ub in 0" && r.2 == 0
#guard endKind (storeBackJoin.replace "store i32 0" "store i32 2") == "exit 5"
#guard (runUB (storeBackJoin.replace "store i32 0" "store i32 2")).1 == "exit 5"

/-- The store-back before the join: unordered with the thread's store. -/
def storeBackRace : String :=
  (storeBackJoin.replace "  call void @g(ptr @q)\n" "").replace
    "  %h = load i64" "  call void @g(ptr @q)\n  %h = load i64"

-- The store-back's load and its store are each a plain access of `@q`'s four bytes, so each races
-- with the thread's store: eight racing byte pairs, four per racing pair of `i32` accesses.
#guard (runUB storeBackRace).2 == 8


/-! ## Simultaneous joins over the guessing heap

The guessing heap keeps no joins in progress (`LShared.joins?` is `none`: its steps read nothing
shared beside the log, `tprogG_redrawOn`), so its thread step judges no simultaneous joins of one
thread. FVM's pool does: a join of a thread that has not ended faults as soon as another thread
waits to join it too (`JoinFail.pending`), whether that thread ends or not, a join fault, UB by
FVM's default kind. Over the whole memory the thread step judges them first, when the second join
blocks (`joinNote`). Until FVM 0.4.0 the pool judged a join only when it woke, which a join of a
thread that never ends never does, and `joinCycle` pinned that gap at `stop`. A cycle of joins with
one join per thread is no simultaneous join: the run stops with every thread blocked
(`joinMutual`). -/

/-- Why the join fault that ends `main`'s run of `src` over the guessing heap under `sched` failed
(`JoinFail`), or `none` when the run ends otherwise. -/
def joinWhyG (src : String) (sched : Nat → Nat := fun _ => 0) (pick : Pick := pickSC) :
    Option JoinFail :=
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error _ => none
  | .ok (m, f) =>
    match Concurrency.run (tprogG (H := GMem pick) {} m) (porc sched)
        (gThreadsInit pick (entrySetup m f [])) with
    | .ret _ (.error (_, .join _ why), _) => some why
    | _ => none

/-- `main` creates `@waiter`, which joins `main` (`pthread_t` `1`), stores its id in `@c`, creates
`@joiner`, which joins the thread `@c` names, and joins `@waiter` itself. `main` and `@waiter` wait
for each other, so `@waiter` never ends, and `main`'s and `@joiner`'s joins of it are simultaneous:
UB ("The results of multiple simultaneous calls to pthread_join() specifying the same target
thread are undefined", POSIX.1-2024 `pthread_join`). -/
def joinCycle : String := "
@c = global i64 0, align 8
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @waiter(ptr %arg) {
  %j = call i32 @pthread_join(i64 1, ptr null)
  ret ptr null
}
define ptr @joiner(ptr %arg) {
  %id = load i64, ptr @c, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  ret ptr null
}
define i32 @main() {
  %tw = alloca i64, align 8
  %rw = call i32 @pthread_create(ptr %tw, ptr null, ptr @waiter, ptr null)
  %w = load i64, ptr %tw, align 8
  store i64 %w, ptr @c, align 8
  %tj = alloca i64, align 8
  %rj = call i32 @pthread_create(ptr %tj, ptr null, ptr @joiner, ptr null)
  %jw = call i32 @pthread_join(i64 %w, ptr null)
  ret i32 0
}"

-- Over the whole memory: UB at the second join's block, whichever of the two joins comes second.
#guard [fun _ => 0, fun n => n, fun n => n / 2].all fun sc =>
  (LLVM2Lean.Tests.IR.Concurrency.Thread.runPoolMem joinCycle sc).startsWith "ub in "
-- Over the guessing heap: the pool faults one of the two joins of `@waiter` (pool id code `1`,
-- `main`'s first child) once both wait, for the other pending (`JoinFail.pending`): a join fault,
-- UB, under each schedule.
#guard [fun _ => 0, fun n => n, fun n => n / 2].all fun sc =>
  let r := (runG joinCycle sc).1
  r.startsWith "join fault " && r.endsWith " 1" && joinWhyG joinCycle sc == some .pending

/-- `joinCycle` without `@joiner`: `main` and `@waiter` join each other, one join of each thread,
so no two joins of one thread are simultaneous; every thread ends blocked, and the run stops with
no fault, over the guessing heap and over the whole memory. -/
def joinMutual : String :=
  joinCycle.replace
    "  %tj = alloca i64, align 8\n  %rj = call i32 @pthread_create(ptr %tj, ptr null, ptr @joiner, ptr null)\n"
    ""

#guard [fun _ => 0, fun n => n].all fun sc =>
  (runG joinMutual sc).1 == "stop" &&
    LLVM2Lean.Tests.IR.Concurrency.Thread.runPoolMem joinMutual sc == "stop"

end LLVM2Lean.Tests.IR.Concurrency.Bind.Guess
