import LLVM2Lean.Tests.IR.Concurrency.LogHeap
import LLVM2Lean.IR.Concurrency.Bind.RuleRun

/-!
# Tests of a run's data races and of runs under the race rule (`IR/Concurrency/Bind/RuleRun.lean`,
`IR/Concurrency/LogHeap.lean`), as `llvm2lean-run --races` and `--race-rule` report them

The difftest's threaded programs (`threads/`) and programs written for the rule (`Races/`), under
sampled schedules (samples, not proofs). `rulePairs` gives a run's data races, by RC11's
happens-before as the rule computes it; `ruleRun` the run under the rule. The interpreter's
fields are tested in `LLVM2Lean/Tests/InterpCli/Races.lean`.
* `race_counter` is racy: its races are 4-byte pairs at one location, between the two threads, and
  under the rule three loads read poison and `printf`'s `noundef` argument makes the run UB;
* `mutex_counter` and `create_join` are race free;
* `Races/unused_read.ll`: `main` loads `@x` while its thread stores to it and drops the value. The
  read races, so the rule poisons it, and the run is still defined: it returns `0`;
* `Races/mixed_atomic.ll`: an atomic `i16` load inside an `i32` another thread stores atomically.
  Two atomic accesses of different extents race (LangRef `c46feed:4138-4146`), in `rulePairs`, in
  the logging heap's judgement (`scRaces`) and under the rule, where the load reads poison and the
  branch on it is UB; with an `i32` load, the same bytes, there is no race. Under every schedule:
  where the store is logged first the load reads it but does not synchronise with it (LangRef
  `c46feed:4260-4266`: only a perfectly overlapping acquire does), so the two still race;
* `Races/mixed_mp.ll`: message passing through an `i32` flag released and acquired by an `i8`
  load: no synchronisation, so the flag's accesses and the message's race, and the branch on the
  flag is UB under the rule; with an `i32` load, none races. Under the schedules where `main` loads
  the flag before the thread stores it (`0`, `3`), the run that poisons the load ends in its UB
  before the store; the rule's runs are silent (`pRunSilWith`): `main` is silenced at its UB and
  the thread goes on, so the store is logged, races with the load, and the second run is a
  fixpoint, UB, under every schedule (a truncated run would make the rounds alternate, with no
  fixpoint). The output reported is the output before the first UB, and with no UB the silent run
  is the truncating run;
* `Races/mixed_relseq.ll`: a release sequence through an `i16` update of an `i32` released flag:
  the update continues no release sequence (only perfectly overlapping read-modify-writes do), so
  an `i16` acquire load that reads it synchronises with nothing; with `i32` throughout, none
  races; UB under every schedule, as `mixed_mp`;
* `Races/mixed_mp_spin.ll`: `mixed_mp` with the flag's store after a spin on a relaxed `@go` that
  `main` sets after its branch: in the run that poisons the load, `main` is silenced at its UB and
  the thread spins until the fuel runs out, never storing the flag, so the load races with no
  write of that run: the rounds alternate, no fixpoint (`unsupported`). UB from the race seen in an
  earlier run is the open alternative;
* the registry binds the runs under the rule (`ruleRunRWith`): `xthread/t4_nofreeobj_during.ll`,
  where another thread frees a `nofreeobj` argument's object during the call, is UB under the rule
  as its record is (schedules 1 and 2; under `det` the main thread spins until the fuel runs out,
  and under the rule it does at every schedule, waiting for the worker silenced at its UB);
* what a run under the rule is tied to: the silent runs over the registry that `--race-rule` takes
  (`pRunRSilWith`) of `mixed_mp` and `t4_nofreeobj_during` finish within their fuel with a first
  fault, so `pRunRSilWith_done` makes each a run with silenced threads of `tprogR` over the
  poisoning heap, a letter-first report of that program for a model over its log
  (`LetterFirst.End.Inv.reports`), not of the program the bindings judge;
* `Races/copy_race.ll`: a `memcpy` whose read races: under the rule the copy copies poison, and the
  branch on the copied value is UB, as with a load and a store;
* `Races/cstr_race.ll`: a racing `strlen` read, which the heap cannot poison (its extent depends
  on its bytes): `unsupported` under the rule, not a fixpoint;
* `Races/unordered.ll`: an `unordered` load in a module that spawns is `unsupported` on the logging
  and poisoning heaps (LangRef gives it no coherence, the models do);
* message passing through a flag released and acquired at the system scope is race free; at
  `syncscope("singlethread")` the release and the acquire would synchronise no two threads
  (LangRef `c46feed:4294-4298`), and whether the flag's accesses race is the target's
  (`:4138-4146`): the front end rejects such an access in a module that may run threads
  (`Elab.checkSingleThreadScope`);
* fences, in `rulePairs` and in the logging heap's judgement (`scRaces`): a `fence release` before
  a `monotonic` store that an `acquire` load reads, and a `release` store that a `monotonic` load
  reads before a `fence acquire`, synchronise; without the fence the message races. Through a
  third thread that reads one flag `monotonic`, fences, then stores another `monotonic`, the
  chain is ordered when the fence is `acq_rel` or `seq_cst`, which acquires before it releases, and
  not when it is only `release` or only `acquire`;
* an external call's `initializes` write (`poisonInitializes`) is a write of the calling thread:
  it races with another thread's load of the range that nothing orders with the call (in
  `rulePairs` and `scRaces`; under the rule the load reads poison), and not when the call comes
  before the thread's creation;
* `ruleRacy`, which looks only at each thread's latest covering write when it decides what hides a
  write from a read, gives the racing reads that the search over every covering write gives, on
  these runs, with no read poisoned and with the rule's poisoned reads (`mutex_counter` too, run
  once: too slow for every build).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Races

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.LogHeap (raceO0 raceO2 mutexO0 createJoinO0 runLog)
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc)

/-! ## The programs -/

/-- The program with a racing read it does not use. -/
def unusedRead : String := include_str "Races/unused_read.ll"

/-- Two atomic accesses of different extents. -/
def mixedAtomic : String := include_str "Races/mixed_atomic.ll"

/-- The same with an atomic `i32` load: the same bytes as the store. -/
def sameAtomic : String :=
  (mixedAtomic.replace "load atomic i16, ptr @g seq_cst, align 2"
    "load atomic i32, ptr @g seq_cst, align 4").replace "icmp eq i16" "icmp eq i32"

/-- A copy whose read races. -/
def copyRace : String := include_str "Races/copy_race.ll"

/-- A racing C string read. -/
def cstrRace : String := include_str "Races/cstr_race.ll"

/-- An `unordered` load in a module that spawns. -/
def unorderedSrc : String := include_str "Races/unordered.ll"

/-- Message passing through an `i32` flag acquired by an `i8` load. -/
def mixedMp : String := include_str "Races/mixed_mp.ll"

/-- The same with an `i32` load: the same bytes as the flag's store. -/
def sameMp : String :=
  (mixedMp.replace "load atomic i8, ptr @f acquire, align 1"
    "load atomic i32, ptr @f acquire, align 4").replace "icmp eq i8" "icmp eq i32"

/-- A release sequence through an `i16` update of an `i32` released flag. -/
def mixedRelSeq : String := include_str "Races/mixed_relseq.ll"

/-- `mixedMp` with the flag's store waiting for `main`'s go-ahead, given after its branch. -/
def mixedMpSpin : String := include_str "Races/mixed_mp_spin.ll"

/-- `mixedMp` with the thread printing `late` after its store of the flag. -/
def mixedMpLate : String :=
  (mixedMp.replace "  store atomic i32 1, ptr @f release, align 4\n  ret ptr null"
    "  store atomic i32 1, ptr @f release, align 4\n  %p = call i32 (ptr, ...) @printf(ptr @late)\n  ret ptr null").replace
    "declare i32 @pthread_join(i64, ptr)"
    "declare i32 @pthread_join(i64, ptr)\ndeclare i32 @printf(ptr, ...)\n@late = private constant [6 x i8] c\"late\\0A\\00\""

/-- The same with an `i32` update and an `i32` load: a release sequence. -/
def sameRelSeq : String :=
  ((mixedRelSeq.replace "atomicrmw add ptr @f, i16 0 monotonic, align 2"
    "atomicrmw add ptr @f, i32 0 monotonic, align 4").replace
    "load atomic i16, ptr @f acquire, align 2" "load atomic i32, ptr @f acquire, align 4").replace
    "icmp eq i16" "icmp eq i32"

/-- Another thread frees a `nofreeobj` argument's object during the call: the registry's UB. -/
def nofreeobjDuring : String := include_str "xthread/t4_nofreeobj_during.ll"

/-! ## Running them -/

/-- The module of `src` and its `main`. -/
def elabMain (src : String) : Except String (Module × FnId) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  pure (m, f)

/-- The accesses of the run of `main` of `src` under schedule `N`, the reads `P` poisoned. -/
def accs (src : String) (N : Nat := 0) (P : List PRead := []) : List RAcc :=
  match elabMain src with
  | .ok (m, f) => ruleAccs P (pRun m f N 200000 P).2
  | .error _ => []

/-- The accesses of the silent run of `main` of `src` under schedule `N`, the reads `P` poisoned
(`pRunSil`, as the rule's runs), with its end as recorded. -/
def silAccs (src : String) (N : Nat := 0) (P : List PRead := []) :
    (String × Nat × String) × List RAcc :=
  match elabMain src with
  | .ok (m, f) => let r := pRunSil m f N 200000 P; (r.1, ruleAccs P r.2)
  | .error e => (("error", 0, e), [])

/-- With no UB, the silent run is the truncating run: the same end and the same log. -/
def silSame (src : String) (N : Nat := 0) : Bool :=
  match elabMain src with
  | .ok (m, f) =>
    let a := pRun m f N 200000 []
    let b := pRunSil m f N 200000 []
    a.1 == b.1 && a.2.length == b.2.length &&
      (ruleAccs [] a.2).map (·.pos) == (ruleAccs [] b.2).map (·.pos)
  | .error _ => false

/-- The data races of the run of `main` of `src` under schedule `N`. -/
def pairs (src : String) (N : Nat := 0) : List (RAcc × RAcc) := rulePairs (accs src N)

/-- The run of `main` of `src` under the rule, schedule `N`, at most `fuel` steps a run and `ext`
after its first UB. -/
def rr (src : String) (N : Nat := 0) (fuel : Nat := 200000) (ext : Nat := ruleExtension) :
    RuleOut :=
  match elabMain src with
  | .ok (m, f) => ruleRun m f N fuel 6 ext
  | .error e => { verdict := "error", detail := e }

/-- Every race is between two threads, both accesses at `(offset, size)`. -/
def allAt (ps : List (RAcc × RAcc)) (loc : Nat × Nat) : Bool :=
  ps.all fun (a, b) => a.tid != b.tid &&
    [a, b].all fun x => (x.lab.acc?.map fun (l, _, _) => (l.off, l.size)) == some loc

/-- A run under the rule ended in UB with message `msg`, `n` reads poisoned, at a fixpoint. -/
def ubAt (msg : String) (n : Nat) (o : RuleOut) : Bool :=
  o.verdict == "ub" && o.detail == msg && o.poison.length == n && o.fixed

/-! ## `race_counter`: racy -/

#guard !(pairs raceO0).isEmpty && allAt (pairs raceO0) (0, 4)
#guard !(pairs raceO0 1).isEmpty && allAt (pairs raceO0 1) (0, 4)
#guard !(pairs raceO2 1).isEmpty && allAt (pairs raceO2 1) (0, 4)
-- Under `det`: `main`'s read and write against the child's read and write, three pairs.
#guard (pairs raceO0).length == 3
#guard ubAt "argument 1 violates noundef" 3 (rr raceO0)

/-! ## `mutex_counter` and `create_join`: race free -/

#guard (pairs mutexO0).isEmpty
#guard (pairs createJoinO0).isEmpty
#guard (pairs createJoinO0 3).isEmpty

/-! ## A racing read that is not used: defined under the rule -/

#guard (pairs unusedRead).length == 1 && allAt (pairs unusedRead) (0, 4)
#guard let o := rr unusedRead
  o.verdict == "ret" && o.value == 0 && o.stdout == "done\n" && o.poison.length == 1 && o.fixed
#guard let o := rr unusedRead 2; o.verdict == "ret" && o.value == 0 && o.poison.length == 1

/-! ## Atomic accesses of different extents race -/

#guard let ps := pairs mixedAtomic
  ps.length == 1 && ps.all fun (a, b) => a.tid != b.tid &&
    (a.lab.mode?.map Concurrency.ModeClass.atomic) == some true &&
    (b.lab.mode?.map Concurrency.ModeClass.atomic) == some true
#guard ubAt "br on poison" 1 (rr mixedAtomic)
-- Schedule 1 logs the store first: the load reads it, and a read of another extent does not
-- synchronise with the write it reads, so the pair still races and the load still reads poison.
#guard let ps := pairs mixedAtomic 1; ps.length == 1 && ps.all fun (a, _) => a.lab.isW
#guard [1, 2, 3, 4, 5].all fun N => (pairs mixedAtomic N).length == 1
#guard [1, 2].all fun N => ubAt "br on poison" 1 (rr mixedAtomic N)
#guard (pairs sameAtomic 1).isEmpty
#guard (pairs sameAtomic).isEmpty
#guard let o := rr sameAtomic; o.verdict == "ret" && o.value == 2 && o.poison.isEmpty
-- The logging heap's judgement counts the pair too, and not the same-extent one.
#guard (runLog mixedAtomic).2.2 == 1
#guard (runLog sameAtomic).2.2 == 0

/-! ## A racing copy reads poison under the rule -/

#guard (pairs copyRace).length == 1 && allAt (pairs copyRace) (0, 4)
#guard ubAt "br on poison" 1 (rr copyRace)
#guard ubAt "br on poison" 1 (rr copyRace 1)

/-! ## A racing C string read: unsupported under the rule -/

#guard !(pairs cstrRace).isEmpty && allAt (pairs cstrRace) (0, 1)
#guard let o := rr cstrRace
  o.verdict == "unsupported" && o.detail.startsWith pUnpoisonable && !o.fixed

/-! ## `unordered` in a module that spawns: unsupported -/

#guard let o := rr unorderedSrc; o.verdict == "unsupported" && o.detail == CReq.unorderedMsg
#guard (runLog unorderedSrc).1 == "error in 0"

/-! ## A `singlethread` release and acquire synchronise no two threads -/

/-- Message passing: the child stores `@x`, then stores `1` to the flag `@f` with `release` at
`scope`; `main` loads the flag with `acquire` at `scope` and, if it reads `1`, loads `@x`. -/
def mpSrc (scope : String) : String := s!"
@x = global i32 0
@f = global i32 0

define ptr @t(ptr %a) \{
  store i32 1, ptr @x, align 4
  store atomic i32 1, ptr @f {scope} release, align 4
  ret ptr null
}

define i32 @main() \{
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  %v = load atomic i32, ptr @f {scope} acquire, align 4
  %c = icmp eq i32 %v, 1
  br i1 %c, label %rd, label %end
rd:
  %y = load i32, ptr @x, align 4
  br label %end
end:
  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
"

/-- The scope `singlethread`. -/
def single : String := "syncscope(\"singlethread\")"

-- Under schedule 1 the child runs first and `main` reads the flag at `1`, then `@x` (eight
-- accesses). At the system scope the release synchronises with the acquire: no race.
#guard (pairs (mpSrc "") 1).isEmpty && (accs (mpSrc "") 1).length == 8
#guard let o := rr (mpSrc "") 1; o.verdict == "ret" && o.poison.isEmpty && o.fixed
-- At `singlethread` neither would synchronise with another thread's, and whether the accesses
-- race is the target's (LangRef `c46feed:4138-4146`): the module is `unsupported`
-- (`Elab.checkSingleThreadScope`), never UB.
#guard (pairs (mpSrc single) 1).isEmpty
#guard let o := rr (mpSrc single) 1
  o.verdict == "error" &&
    (o.detail.splitOn "unsupported syncscope(\"singlethread\") access").length > 1

/-! ## Accesses of different extents synchronise nothing -/

-- An `i8` acquire load of an `i32` release flag, the thread running first (schedule 1): the
-- load reads the flag at `1` but synchronises with nothing, so the flag's accesses and `@x`'s
-- race, and under the rule the branch on the flag is UB. With an `i32` load none races.
#guard (pairs mixedMp 1).length == 2
#guard ubAt "br on poison" 1 (rr mixedMp 1)
#guard (pairs sameMp 1).isEmpty
#guard let o := rr sameMp 1; o.verdict == "ret" && o.poison.isEmpty && o.fixed
-- An `i16` update of the `i32` released flag continues no release sequence: `main`'s `i16`
-- acquire load reads the update and synchronises with nothing; it races with the `i32` store,
-- and `@x`'s accesses race. With `i32` throughout the release sequence holds: no race.
#guard (pairs mixedRelSeq 1).length == 2
#guard ubAt "br on poison" 1 (rr mixedRelSeq 1)
#guard (pairs sameRelSeq 1).isEmpty
#guard let o := rr sameRelSeq 1; o.verdict == "ret" && o.poison.isEmpty && o.fixed

/-! ## Fences synchronise as LangRef's fences do -/

/-- Message passing with fences: the thread `@t` stores `@x`, then a `fence release` if `relF`,
then stores `1` to the flag `@f` at ordering `wo`; `main` loads the flag at ordering `ro` until it
reads `1`, then a `fence acquire` if `acqF`, then loads `@x`. -/
def mpFenceSrc (relF : Bool) (wo ro : String) (acqF : Bool) : String := s!"
@x = global i32 0
@f = global i32 0

define ptr @t(ptr %a) \{
  store i32 1, ptr @x, align 4
{if relF then "  fence release\n" else ""}  store atomic i32 1, ptr @f {wo}, align 4
  ret ptr null
}

define i32 @main() \{
entry:
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  br label %wait
wait:
  %v = load atomic i32, ptr @f {ro}, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %wait, label %go
go:
{if acqF then "  fence acquire\n" else ""}  %y = load i32, ptr @x, align 4
  ret i32 %y
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
"

/-- A chain through a fence of ordering `fo`: the thread `@t1` stores `@x`, then stores `1` to `@f`
with `release`; the thread `@t2` loads `@f` with `monotonic` until it reads `1`, then a
`fence {fo}`, then stores `1` to `@g` with `monotonic`; `main` loads `@g` with `acquire` until it
reads `1`, then loads `@x`. -/
def chainSrc (fo : String) : String := s!"
@x = global i32 0
@f = global i32 0
@g = global i32 0

define ptr @t1(ptr %a) \{
  store i32 1, ptr @x, align 4
  store atomic i32 1, ptr @f release, align 4
  ret ptr null
}

define ptr @t2(ptr %a) \{
entry:
  br label %wait
wait:
  %v = load atomic i32, ptr @f monotonic, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %wait, label %go
go:
  fence {fo}
  store atomic i32 1, ptr @g monotonic, align 4
  ret ptr null
}

define i32 @main() \{
entry:
  %h1 = alloca i64, align 8
  %h2 = alloca i64, align 8
  %r1 = call i32 @pthread_create(ptr %h1, ptr null, ptr @t1, ptr null)
  %r2 = call i32 @pthread_create(ptr %h2, ptr null, ptr @t2, ptr null)
  br label %wait
wait:
  %v = load atomic i32, ptr @g acquire, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %wait, label %go
go:
  %y = load i32, ptr @x, align 4
  ret i32 %y
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
"

/-- Round robin among the ready threads: every waiting loop ends. -/
def roundRobin (n : Nat) : Nat := n

/-- The data races of `src` under the rule's pass at the seeds `1`, `2`, `3` (each a fair sample;
seed `0` would run `main`'s waiting loop alone), and under the logging heap's judgement with
round robin: each the number of racing pairs, all on `@x`'s four bytes. -/
def fenceRaces (src : String) : List Nat :=
  ([1, 2, 3].map fun N => let ps := pairs src N; if allAt ps (0, 4) then ps.length else 99) ++
    [(runLog src roundRobin).2.2]

-- A release fence before a `monotonic` store that an `acquire` load reads: synchronised. Without
-- the fence the store releases nothing, and `@x`'s accesses race.
#guard fenceRaces (mpFenceSrc true "monotonic" "acquire" false) == [0, 0, 0, 0]
#guard fenceRaces (mpFenceSrc false "monotonic" "acquire" false) == [1, 1, 1, 1]
-- A `release` store that a `monotonic` load reads, then an acquire fence: synchronised. Without
-- the fence the load acquires nothing.
#guard fenceRaces (mpFenceSrc false "release" "monotonic" true) == [0, 0, 0, 0]
#guard fenceRaces (mpFenceSrc false "release" "monotonic" false) == [1, 1, 1, 1]
-- An `acq_rel` or `seq_cst` fence acquires before it releases: what `@t2`'s load read is in what
-- its store releases, so `@t1`'s store of `@x` happens before `main`'s load. A `release` fence
-- acquires nothing, an `acquire` one fixes nothing for the store to release: `@x` races.
#guard fenceRaces (chainSrc "acq_rel") == [0, 0, 0, 0]
#guard fenceRaces (chainSrc "seq_cst") == [0, 0, 0, 0]
#guard fenceRaces (chainSrc "release") == [1, 1, 1, 1]
#guard fenceRaces (chainSrc "acquire") == [1, 1, 1, 1]
-- Under the rule the ordered chain reads no poison and returns `@x`'s `1`.
#guard let o := rr (chainSrc "acq_rel") 1
  o.verdict == "ret" && o.value == 1 && o.poison.isEmpty && o.fixed

/-! ## An external call's `initializes` write is a write of the calling thread -/

/-- `main` passes `@x` to the external `@ext`, whose parameter has `initializes((0, 4))` when
`init`: the environment writes those bytes before reading them, so the call poisons them, a write
of `main` (`poisonInitializes`, the request `poisonRun`). The thread `@t` loads `@x`. The call comes
after `pthread_create` (`synced = false`: nothing orders it with the load) or before it (`true`:
the creation orders it before the thread's first step). -/
def envInitSrc (init synced : Bool) : String :=
  let attr := if init then " initializes((0, 4))" else ""
  let call := "  call void @ext(ptr @x)\n"
  s!"
@x = global i32 0

define ptr @t(ptr %a) \{
  %v = load i32, ptr @x, align 4
  ret ptr null
}

define i32 @main() \{
  %th = alloca i64, align 8
{if synced then call else ""}  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
{if synced then "" else call}  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare void @ext(ptr{attr})
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
"

-- Not ordered with the load, the call's write of `@x` races with it, under every schedule: in the
-- race rule's pairs and in the logging heap's judgement; under the rule the load reads poison,
-- which the thread drops.
#guard [0, 1, 2].all fun N =>
  let ps := pairs (envInitSrc true false) N; ps.length == 1 && allAt ps (0, 4)
#guard [0, 1, 2].all fun N => (runLog (envInitSrc true false) fun _ => N).2.2 == 1
#guard let o := rr (envInitSrc true false)
  o.verdict == "ret" && o.value == 0 && o.poison.length == 1 && o.fixed
-- Made before the thread is created, the write happens before the load: no race.
#guard [0, 1, 2].all fun N => (pairs (envInitSrc true true) N).isEmpty
#guard [0, 1, 2].all fun N => (runLog (envInitSrc true true) fun _ => N).2.2 == 0
-- Without `initializes` the call writes nothing the heaps judge: no race.
#guard (pairs (envInitSrc false false)).isEmpty && (runLog (envInitSrc false false)).2.2 == 0

/-! ## The exit writes are writes of the exiting thread -/

/-- `main` passes `@x`, an `i64` (`glob`: `global`, or `constant`, read-only), to the defined `@f`,
whose parameter has the attributes `attr` and whose body is `body` (none: it returns without
storing): its exit writes poison over `@x` (`finalize` for `initializes`, `poisonParam` for
`dead_on_return`), a write of `main`. The thread `@t` loads the `i32` at byte `off` of `@x`. The
call comes after `pthread_create` (`synced = false`: nothing orders it with the load) or before it
(`true`). Under `dead_on_return` the exit poisons only the bytes `@f` wrote through the pointer
(`LangRef c46feed:1929-1934`, `ParamShadow.wrote`). -/
def exitSrc (attr : String) (off : Nat) (synced : Bool) (glob : String := "global")
    (body : String := "") : String :=
  let call := "  call void @f(ptr @x)\n"
  s!"
@x = {glob} i64 0

define void @f(ptr{attr} %p) \{
{body}  ret void
}

define ptr @t(ptr %a) \{
  %q = getelementptr i8, ptr @x, i64 {off}
  %v = load i32, ptr %q, align 4
  ret ptr null
}

define i32 @main() \{
  %th = alloca i64, align 8
{if synced then call else ""}  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
{if synced then "" else call}  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
"

/-- The run's race counts: the race rule's pairs and the logging heap's, under schedule `N`. -/
def exitRaces (src : String) (N : Nat) : Nat × Nat :=
  ((pairs src N).length, (runLog src fun _ => N).2.2)

-- `initializes((0, 4))` at the return poisons the four bytes `@f` did not store: not ordered with
-- the load, the write races with it, under every schedule, in both judgements; under the rule the
-- load reads poison, which the thread drops.
#guard [0, 1, 2].all fun N => exitRaces (exitSrc " initializes((0, 4))" 0 false) N == (1, 1)
#guard [0, 1, 2].all fun N => allAt (pairs (exitSrc " initializes((0, 4))" 0 false) N) (0, 4)
#guard let o := rr (exitSrc " initializes((0, 4))" 0 false)
  o.verdict == "ret" && o.value == 0 && o.poison.length == 1 && o.fixed
-- Made before the thread is created, the write happens before the load; a range the load does not
-- reach, or no attribute, writes nothing it reads: no race.
#guard [0, 1, 2].all fun N => exitRaces (exitSrc " initializes((0, 4))" 0 true) N == (0, 0)
#guard [0, 1, 2].all fun N => exitRaces (exitSrc " initializes((0, 4))" 4 false) N == (0, 0)
#guard [0, 1, 2].all fun N => exitRaces (exitSrc "" 0 false) N == (0, 0)

-- `dead_on_return` poisons only what `@f` wrote through the pointer (`LangRef c46feed:1929-1934`):
-- storing nothing, it writes nothing at its exit, so no load races with the exit.
#guard [0, 1, 2].all fun N => exitRaces (exitSrc " dead_on_return" 4 false) N == (0, 0)
#guard [0, 1, 2].all fun N => exitRaces (exitSrc " dead_on_return" 0 false) N == (0, 0)
#guard [0, 1, 2].all fun N => exitRaces (exitSrc " dead_on_return(4)" 0 false) N == (0, 0)
-- Storing the first four bytes, its exit poisons those four: a load of the last four races with
-- neither write, a load of the first four with the store and with the exit's poison.
#guard [0, 1, 2].all fun N =>
  exitRaces (exitSrc " dead_on_return" 4 false (body := "  store i32 7, ptr %p, align 4\n")) N ==
    (0, 0)
#guard [0, 1, 2].all fun N =>
  let src := exitSrc " dead_on_return" 0 false (body := "  store i32 7, ptr %p, align 4\n")
  allAt (pairs src N) (0, 4) && exitRaces src N == (2, 2)
-- Ordered before the load: no race.
#guard [0, 1, 2].all fun N =>
  exitRaces (exitSrc " dead_on_return" 0 true (body := "  store i32 7, ptr %p, align 4\n")) N ==
    (0, 0)

/-! ## An external call's other effects are not logged -/

/-- `main` passes `@x` to the external `@ext` (no `initializes`) after `pthread_create`, so nothing
orders the call with the thread's load of `@x`, then returns `@x` after the join. -/
def envWriteSrc : String := "
@x = global i32 0

define ptr @t(ptr %a) {
  %v = load i32, ptr @x, align 4
  ret ptr null
}

define i32 @main() {
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  call void @ext(ptr @x)
  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  %v = load i32, ptr @x, align 4
  ret i32 %v
}

declare void @ext(ptr)
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
"

/-- The pool oracle `po` with the main thread's environment answers `env`, then `0`. -/
def withMainEnv (po : POrc) (env : List Nat) : POrc :=
  { po with thr := fun t => if t == Tid.root then Orc.ofList [] env else po.thr t }

/-- The environment's answers at `@ext`: one per byte of `@x`, the only block it may write, then
the action. The first byte is the data byte `7` (`Byte.ofEnv`: answer `2 * 7 + 1`), the others kept
(`0`), then `ret` (`0`). -/
def x7 : List Nat := [2 * 7 + 1, 0, 0, 0, 0]

/-- The accesses of the run of `main` of `src`, a module that spawns, under the pool oracle `po`
(`pRun` with its oracle given). -/
def accsPo (src : String) (po : POrc) : List RAcc :=
  match elabMain src with
  | .ok (m, f) => ruleAccs [] (pRunRWith {} m (entrySetup m f []) po 200000 []).evs.toList
  | .error _ => []

/-- The run of `main` of `src`, a module that spawns, under the rule and the pool oracle `po`
(`ruleRun` with its oracle given). -/
def rrPo (src : String) (po : POrc) : RuleOut :=
  match elabMain src with
  | .ok (m, f) => (ruleRunRWith {} m (entrySetup m f []) po 200000 6 ruleExtension).out
  | .error e => { verdict := "error", detail := e }

-- The environment writes `7` to `@x` (`main` returns it), unordered with the thread's load: a race
-- in LangRef. The heaps do not log the environment step's effects other than its `initializes`
-- writes (`IR/Concurrency/LogHeap.lean`, module doc), so no race is found and the load reads no
-- poison: an under-approximation of the races, which this pins.
#guard [0, 1, 2].all fun N =>
  let r := runLog envWriteSrc (po := withMainEnv (porc fun _ => N) x7); r.1 == "exit 7" && r.2.2 == 0
#guard [0, 1, 2].all fun N => (rulePairs (accsPo envWriteSrc (withMainEnv (POrc.ofSeed N) x7))).isEmpty
#guard let o := rrPo envWriteSrc (withMainEnv (POrc.ofSeed 0) x7)
  o.verdict == "ret" && o.value == 7 && o.poison.isEmpty && o.fixed

/-! ## Silent continuation: a write after a read's UB is judged -/

-- Under schedule 0 `main` loads the flag before the thread stores it. The first run poisons
-- nothing, and the store races with the load; the second poisons the load, `main` is silenced at
-- the branch's UB, and the thread goes on and stores: the load races with it, a fixpoint in two
-- runs, UB. Under every schedule.
#guard [0, 1, 2, 3, 4, 5].all fun N => ubAt "br on poison" 1 (rr mixedMp N)
#guard [0, 1, 2, 3, 4, 5].all fun N => ubAt "br on poison" 1 (rr mixedRelSeq N)
#guard let o := rr mixedMp; o.rounds == 2 && o.silenced == [Tid.root] && !o.extensionCut
#guard let o := rr mixedMp 3; o.rounds == 2 && o.silenced == [Tid.root] && !o.extensionCut
#guard (rr mixedRelSeq).rounds == 2
-- The silent run's log has the store after `main`'s UB; the run as recorded ends at the UB.
#guard let ((v, _, d), as) := silAccs mixedMp 0 (rr mixedMp).poisonReads
  v == "ub" && d == "br on poison" &&
    as.any fun a => a.tid != Tid.root && a.lab.isW &&
      (a.lab.acc?.map fun (x, _, md) => (x.size, md)) == some (4, .atom .release .system)
-- The output reported is the output before the first UB: the thread prints `late` after it.
#guard let o := rr mixedMpLate; ubAt "br on poison" 1 o && o.stdout == ""
-- A sequential module, and runs with no UB, run as the truncating run.
#guard [raceO0, unusedRead, sameMp, createJoinO0].all (silSame ·)
#guard silSame mixedMp && silSame sameMp 1
-- The flag's store waits for `main`'s go-ahead, given after its branch: in the run that poisons
-- the load the thread spins until the fuel runs out and never stores the flag, so the load races
-- with no write of that run, and the rounds alternate: no fixpoint, under these schedules.
#guard [0, 1].all fun N =>
  let o := rr mixedMpSpin N 400
  o.verdict == "nofixpoint" && o.rounds == 6 && !o.fixed

/-! ## The registry binds the runs under the rule -/

-- The record over the registry is UB (`Interp`'s `runPool`), and so is the run under the rule,
-- which runs over the registry too (`ruleRunRWith`), with no read poisoned.
-- The rule's run is silent: the worker is silenced at its UB and `main`, which waits for its
-- signal, spins until the fuel runs out (here 5000 steps); the verdict is the first fault's.
#guard [1, 2].all fun N =>
  let o := rr nofreeobjDuring N 5000
  o.verdict == "ub" && o.detail.startsWith "nofreeobj" && o.poison.isEmpty && o.fixed &&
    o.silenced == [Tid.root.child 0]
-- With a cap of 1000 steps after the first UB (`ruleExtension`), the spin is cut there: the same
-- verdict, `extensionCut`.
#guard
  let o := rr nofreeobjDuring 1 200000 1000
  o.verdict == "ub" && o.detail.startsWith "nofreeobj" && o.poison.isEmpty && o.fixed &&
    o.extensionCut

/-! ## What a run under the rule is tied to (`pRunRSilWith_done`) -/

/-- How the silent run over the registry of `main` of `src` ends (`pRunRSilWith`, the run
`--race-rule` takes in a module that spawns), schedule `N`, the reads `P` poisoned: when the module
spawns and the run finishes within its fuel, whether it has a first fault and whether it was cut;
otherwise `none`. A finished run is one `pRunRSilWith_done` applies to. -/
def rsilEnd (src : String) (N : Nat) (P : List PRead) (fuel : Nat := 200000)
    (ext : Nat := ruleExtension) : Option (Bool × Bool) :=
  match elabMain src with
  | .ok (m, f) =>
    if !m.spawns then none else
    match pRunRSilWith {} m (entrySetup m f []) (POrc.ofSeed N) fuel ext P with
    | .done _ e => some (e.st.first.isSome, e.cut)
    | _ => none
  | .error _ => none

-- `mixed_mp`'s fixpoint run: `main` silenced at its UB, the thread finishing, a first fault, not
-- cut; `nofreeobj_during`'s run, finished by its cap after the worker's UB.
#guard rsilEnd mixedMp 0 (rr mixedMp).poisonReads == some (true, false)
#guard rsilEnd nofreeobjDuring 1 [] 200000 1000 == some (true, true)

/-- **What a finished silent run over the registry is**: with a first fault, a letter-first report
(`LetterFirst.Reports`) of `tprogR` over the poisoning heap from the start that holds its poisoned reads, for
every model of runs over `Ev Event LogEv` that accepts its log. No binding judges such logs: the
LLVM bindings under the rule judge `tprogG` at `GMem pick` (RuleRun's *What a run is tied to*). -/
example {Mdl : RunModel (Ev Event LogEv)} (cfg : SemCfg) (m : Module)
    (setup : MG RPMem CallTarget) (N fuel ext : Nat) (P : List PRead)
    {out : Array (Ev Event LogEv)} {e : LetterFirst.End (StG RPMem) RPSh Outcome Event (TCtlG RPMem) Ret}
    (h : pRunRSilWith cfg m setup (POrc.ofSeed N) fuel ext P = .done out e)
    {f : LetterFirst.FirstFault (StG RPMem) RPSh Outcome Event (TCtlG RPMem) Ret} (hf : e.st.first = some f)
    (hm : Mdl (.fin out.toList)) :
    LetterFirst.Reports Mdl (tprogR (H := PMem) cfg m) (POrc.ofSeed N)
      (pThreadsInitR P setup m.spawns) :=
  (pRunRSilWith_done cfg m setup (POrc.ofSeed N) fuel ext P h).reports hf hm

/-! ## `ruleRacy` against the search over every covering write -/

/-- The racing reads by the definition: a write is hidden from a read when any covering write
happens between them. -/
def racyBySearch (as : List RAcc) : List Nat :=
  let ws := as.filter fun a => a.lab.isW
  (as.filter fun r => r.lab.isR).filterMap fun r =>
    let near := ws.filter fun w => w.pos != r.pos && w.overlaps r
    let may := near.filter fun w =>
      !r.hb w && !(near.any fun w' => w'.covers r && w.hb w' && w'.hb r)
    let S := r :: may
    if S.any fun a => S.any fun b => a.races b then some r.pos else none

/-- `ruleRacy` and the search agree on the run of `main` of `src` under schedule `N`, with no read
poisoned and with the rule's poisoned reads. -/
def agree (src : String) (N : Nat) : Bool :=
  [[], (rr src N).poisonReads].eraseDups.all fun P =>
    let as := accs src N P
    !as.isEmpty && ruleRacy as == racyBySearch as

/-- The same on the silent run (`pRunSil`, the rule's), where it differs from the truncating run:
a thread silenced at its UB, the others going on. -/
def agreeSil (src : String) (N : Nat) : Bool :=
  [[], (rr src N).poisonReads].eraseDups.all fun P =>
    let as := (silAccs src N P).2
    !as.isEmpty && ruleRacy as == racyBySearch as

#guard agree raceO0 0
#guard agree raceO0 1
#guard agree raceO2 1
#guard agree createJoinO0 0
#guard agree unusedRead 0
#guard agree mixedAtomic 0
#guard agree mixedAtomic 1
#guard agree mixedMp 1
#guard agree mixedRelSeq 1
#guard agreeSil mixedMp 0
#guard agreeSil mixedRelSeq 3
#guard agree copyRace 1
-- `mutex_counter` (a lock's word written in a loop, where the search is cubic) agrees too, but
-- takes about 90 s here: checked once, not on every build.

/-! ## An `unordered` access: UB first, then the refusal (as on the logging heap) -/

/-- A module that spawns, whose `main` makes an `unordered` load through `ptr` (after the spawn). -/
def unorderedLoad (ptr : String) : String := s!"
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @child(ptr %a) \{
  ret ptr null
}
define i32 @main() \{
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @child, ptr null)
  %v = load atomic i32, ptr {ptr} unordered, align 4
  ret i32 %v
}"

-- Under the rule (the poisoning heap): through poison, UB; through `@g`, refused.
#guard (rr (unorderedLoad "poison")).verdict == "ub"
#guard (rr (unorderedLoad "@g")).verdict == "unsupported"

/-! ## The frame law (`LHeapFrame`) of the poisoning heap, alone, in a launch and with the
registry -/

example : LHeapFrame PMem := inferInstance
example : LHeapFrame (Regioned PMem) := inferInstance
example : LHeapFrame RPMem := inferInstance

end LLVM2Lean.Tests.IR.Concurrency.Races
