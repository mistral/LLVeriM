import Interp
import LLVM2Lean.Tests.IR.Concurrency.Races
import LLVM2Lean.Tests.IR.Concurrency.Launch.Rule

/-!
# Tests of `llvm2lean-run --races` and `--race-rule` (`Interp.lean`, *Races*)

The fields the two options add to a record, through `runFile` as `llvm2lean-run` runs a file, on the
programs of `LLVM2Lean/Tests/IR/Concurrency/Races.lean` (which tests the runs themselves), under sampled
schedules: samples, not proofs (`races_complete: false`).
* `race_counter`: the record is the SC run's; `races` names `@counter` and two threads;
  `race_rule` is UB at `printf`'s `noundef` argument with the three poisoned reads listed, reads
  of `@counter` by both threads; under `--outcomes` every run sampled (`det` and the seeds, each
  under the rule at its own pool oracle) gives that UB, and each race carries the modes that
  showed it;
* `mutex_counter`, `create_join`: no race, and the run under the rule is the record's;
* `Races/unused_read.ll`: one race on `@x`, and under the rule `ret 0` with the read poisoned;
* `Races/mixed_atomic.ll`: the race is between two `seq_cst` accesses, also under `sched:1`,
  where the store is logged first and the load reads it (a read of another extent synchronises
  with nothing), and the run under the rule is UB there too;
* `Races/mixed_mp.ll` under `det` and `sched:3`, where `main` loads the flag before the thread
  stores it: the run under the rule is UB at a fixpoint in two runs, `main` silenced at its UB
  (`silenced`) while the thread goes on and stores the flag; `Races/mixed_mp_spin.ll`, whose store
  waits for `main`'s go-ahead after its UB: no fixpoint, `unsupported`, with a small fuel; the
  number of runs under the rule (`--race-rule-rounds`);
* `xthread/t4_nofreeobj_during.ll` (another thread frees a `nofreeobj` argument's object during
  the call): under `--race-rule` alone the run under the rule is the record's registry UB, as it
  runs over the registry too; with `--races` the logging run ends as the record (no
  `races_detail`);
* `Races/unordered.ll`: the record is the SC run's, the logging run's `unsupported` end is reported
  (`races_detail`), and the run under the rule is `unsupported`;
* a module without threads: no race, `races_complete: true`;
* volatile accesses across threads: a flag the thread sets and `main` reads after the join, no race
  and the record's result under the rule; `Races/unused_read.ll` with its racing read volatile, or
  read by a volatile `llvm.memcpy`: the run under the rule is `unsupported` (a racing volatile
  read's value is the target's); with the thread's write volatile instead, the plain read reads
  poison as before;
* a global the localization refusal exempts (`Module.locKept`): `c77`'s program with a counted use
  of `@G` added to `@f`'s entry ends `ret 1`, under the rule too; `c77` itself is refused (rule
  R09);
* GPU launches (`--gpu --launch`, `runLaunchFile`), on the kernels of
  `LLVM2Lean/Tests/IR/Concurrency/Launch/Rule.lean`: `k07_local_const`'s race on `@g_counter`
  (the kernel without its `contract` flags), the run under the rule the record's; a message read across two groups, poison in the buffer under the rule and
  UB when branched on; `k03_reduce`, no race and the record's result under the rule; an early
  return before a barrier (`Launch/Barrier.lean`), an exit-order breach whose record is `ub`, and
  threads at two barrier calls, a divergence whose record is `ub` too;
* the command line.
-/

namespace LLVM2Lean.Tests.InterpCli.Races

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp
open LLVM2Lean.Tests.IR.Concurrency.LogHeap (raceO0 raceO2 mutexO0 createJoinO0)
open LLVM2Lean.Tests.IR.Concurrency.Races (unusedRead mixedAtomic unorderedSrc nofreeobjDuring
  mixedMp mixedMpSpin)

/-- A module without threads. -/
def seqSrc : String := "define i32 @main() {\n  ret i32 3\n}\n"

/-- Run `src` as `llvm2lean-run --races --race-rule` would, with `mode`, at most `fuel` steps a run. -/
def runR (src : String) (mode : Mode := .det) (fuel : Nat := 10000000) : Record :=
  runFile fuel "t.ll" src.toUTF8 mode {} {} { races := true, rule := true }

/-- Run `src` as `llvm2lean-run --race-rule` would (without `--races`), with `mode`, at most `fuel`
steps a run. -/
def runRule (src : String) (mode : Mode := .det) (fuel : Nat := 10000000) : Record :=
  runFile fuel "t.ll" src.toUTF8 mode {} {} { rule := true }

/-- A member of a JSON object. -/
def jget (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj fs => fs.lookup k
  | _ => none

/-- The elements of a JSON array (none for another value). -/
def elems : Option JVal → List JVal
  | some (.arr vs) => vs
  | _ => []

/-- A JSON string, if it is one. -/
def str? : Option JVal → Option String
  | some (.str s) => some s
  | _ => none

/-- A JSON number, if it is one. -/
def num? : Option JVal → Option Nat
  | some (.num n) => some n
  | _ => none

/-- The races a record reports. -/
def racesOfR (r : Record) : List JVal := elems (r.extra.lookup "races")

/-- The run under the rule a record reports. -/
def ruleOfR (r : Record) : JVal := (r.extra.lookup "race_rule").getD .null

/-- Both accesses of every race are on `obj`, and of different threads. -/
def allOn (obj : String) (r : Record) : Bool :=
  (racesOfR r).all fun e =>
    let a := (jget e "first").getD .null
    let b := (jget e "second").getD .null
    str? (jget a "object") == some obj && str? (jget b "object") == some obj &&
      num? (jget a "thread") != num? (jget b "thread")

/-- The run under the rule is UB at `printf`'s `noundef` argument, `n` reads poisoned, at a
fixpoint. -/
def ruleUB (n : Nat) (r : Record) : Bool :=
  let j := ruleOfR r
  str? (jget j "verdict") == some "ub" &&
    str? (jget j "ub_message") == some "argument 1 violates noundef" &&
    (elems (jget j "poisoned")).length == n && (jget j "fixpoint" matches some (.bool true))

/-- The run under the rule is `ret` with exit status `v` and output `out`, `n` reads poisoned, at
a fixpoint. -/
def ruleRet (v : Nat) (out : String) (n : Nat) (r : Record) : Bool :=
  let j := ruleOfR r
  str? (jget j "verdict") == some "ret" && num? (jget j "value") == some v &&
    str? (jget j "stdout") == some out && (elems (jget j "poisoned")).length == n &&
    (jget j "fixpoint" matches some (.bool true))

/-! ## `race_counter`: racy -/

#guard let r := runR raceO0; r.verdict == "ret" && !(racesOfR r).isEmpty && allOn "@counter" r
#guard (runR raceO0).extra.lookup "races_complete" matches some (.bool false)
#guard ruleUB 3 (runR raceO0)
#guard let r := runR raceO2 (.sched 1); !(racesOfR r).isEmpty && allOn "@counter" r && ruleUB 3 r
-- The poisoned reads are reads of `@counter`, by both threads.
#guard let ps := elems (jget (ruleOfR (runR raceO0)) "poisoned")
  ps.all (fun a => str? (jget a "object") == some "@counter" &&
    str? (jget a "access") == some "read") &&
    (ps.map fun a => num? (jget a "thread")).eraseDups.length == 2
-- Under `--outcomes`, one outcome under the rule for every run sampled, and races with modes.
#guard let r := runR raceO0 (.outcomes 2)
  (elems (r.extra.lookup "race_rule_outcomes")).length == 1 &&
    (racesOfR r).all (fun e => !(elems (jget e "modes")).isEmpty)

/-! ## Race free -/

#guard let r := runR mutexO0; (racesOfR r).isEmpty && ruleRet 0 "120 120\n" 0 r
#guard let r := runR createJoinO0 (.sched 3); (racesOfR r).isEmpty && ruleRet 42 "g = 42\n" 0 r

/-! ## The other programs -/

#guard let r := runR unusedRead; (racesOfR r).length == 1 && allOn "@x" r && ruleRet 0 "done\n" 1 r
#guard (racesOfR (runR mixedAtomic)).all fun e =>
  str? (jget ((jget e "first").getD .null) "mode") == some "seq_cst" &&
    str? (jget ((jget e "second").getD .null) "mode") == some "seq_cst"
-- Under `sched:1` the store is logged first and the load reads it, without synchronising: the
-- pair still races, and the run under the rule is UB.
#guard let r := runR mixedAtomic (.sched 1)
  (racesOfR r).length == 1 && str? (jget (ruleOfR r) "verdict") == some "ub" &&
    str? (jget (ruleOfR r) "ub_message") == some "br on poison"
#guard let r := runR unorderedSrc
  r.verdict == "ret" && (r.extra.lookup "races_detail").isSome &&
    str? (jget (ruleOfR r) "verdict") == some "unsupported"

/-! ## Silent continuation under the rule -/

/-- The run under the rule is UB at `br`, one read poisoned, at a fixpoint in `rounds` runs, the
threads `sil` silenced. -/
def ruleSilUB (rounds : Nat) (sil : List Nat) (r : Record) : Bool :=
  let j := ruleOfR r
  str? (jget j "verdict") == some "ub" && str? (jget j "ub_message") == some "br on poison" &&
    (elems (jget j "poisoned")).length == 1 && (jget j "fixpoint" matches some (.bool true)) &&
    num? (jget j "rounds") == some rounds &&
    (elems (jget j "silenced")).map (num? <| some ·) == sil.map some &&
    (jget j "extension_cut" matches some (.bool false))

-- `main` loads the flag before the thread stores it: the record is defined; under the rule `main`
-- is silenced at its UB, the thread stores the flag, and the second run is a fixpoint.
#guard let r := runR mixedMp; r.verdict == "ret" && ruleSilUB 2 [0] r
#guard ruleSilUB 2 [0] (runRule mixedMp (.sched 3))
-- The flag's store waits for `main`'s go-ahead: no fixpoint (`unsupported`), with a small fuel;
-- with `--race-rule-rounds 3`, three runs.
#guard let r := runFile 400 "t.ll" mixedMpSpin.toUTF8 .det {} {} { rule := true }
  r.verdict == "ret" && str? (jget (ruleOfR r) "verdict") == some "unsupported" &&
    (str? (jget (ruleOfR r) "detail")).any (·.startsWith "race rule: no fixpoint in 6 runs")
#guard let r := runFile 400 "t.ll" mixedMpSpin.toUTF8 .det {} {} { rule := true, rounds := 3 }
  (str? (jget (ruleOfR r) "detail")).any (·.startsWith "race rule: no fixpoint in 3 runs")
-- A run with no UB silences no thread.
#guard let j := ruleOfR (runR mutexO0)
  (jget j "silenced" matches some (.arr [])) && str? (jget j "verdict") == some "ret"

/-! ## The registry binds the run under the rule -/

-- The record over the registry is UB; so is the run under the rule, alone (`--race-rule`), with
-- the same message and nothing poisoned, the worker silenced (`main`, waiting for it, spins until
-- the fuel runs out: a small fuel); with `--races` too, no `races_detail`.
#guard let r := runRule nofreeobjDuring (.sched 1) 5000
  r.verdict == "ub" && str? (jget (ruleOfR r) "verdict") == some "ub" &&
    str? (jget (ruleOfR r) "ub_message") == r.ubMessage &&
    (elems (jget (ruleOfR r) "poisoned")).isEmpty &&
    (jget (ruleOfR r) "fixpoint" matches some (.bool true)) &&
    (elems (jget (ruleOfR r) "silenced")).length == 1 &&
    (r.extra.lookup "races_detail").isNone
/-- `--race-rule --race-rule-extension 2000`. -/
def capOpts : RaceOpts := { rule := true, extension := 2000 }

-- At the default fuel, with a cap of 2000 steps after the first UB (`--race-rule-extension`), the
-- spin is cut: the same verdict, `extension_cut`.
#guard let r := runFile 10000000 "t.ll" nofreeobjDuring.toUTF8 (.sched 1) {} {} capOpts
  r.verdict == "ub" && str? (jget (ruleOfR r) "verdict") == some "ub" &&
    str? (jget (ruleOfR r) "ub_message") == r.ubMessage &&
    (jget (ruleOfR r) "fixpoint" matches some (.bool true)) &&
    (jget (ruleOfR r) "extension_cut" matches some (.bool true))
#guard let r := runR nofreeobjDuring (.sched 1) 5000
  r.verdict == "ub" && (r.extra.lookup "races_detail").isNone &&
    str? (jget (ruleOfR r) "verdict") == some "ub"

/-! ## A module without threads -/

#guard let r := runR seqSrc
  r.verdict == "ret" && (racesOfR r).isEmpty &&
    (r.extra.lookup "races_complete" matches some (.bool true)) && ruleRet 3 "" 0 r

/-! ## Volatile accesses across threads

A module that spawns keeps its volatile accesses (`checkVolatileThreads` rejects only `nvptx64`).
LangRef leaves a racing volatile read's value to the target (`c46feed:4150-4154`), which poison
does not stand for, so under the rule such a read is `unsupported` (`pAccess`); a plain read racing
with a volatile write reads poison. -/

/-- The x86-64 header of the hand-written modules below. -/
def x86Head : String :=
  "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef)
declare i32 @pthread_join(i64 noundef, ptr noundef)
"

/-- A flag (C's `volatile sig_atomic_t`) the thread sets and `main` reads after the join, which
orders the two: no race. -/
def flagJoin : String := x86Head ++ "
@flag = dso_local global i32 0, align 4
define dso_local i32 @main() {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @w, ptr noundef null)
  %0 = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %v = load volatile i32, ptr @flag, align 4
  ret i32 %v
}
define internal ptr @w(ptr noundef %p) {
entry:
  store volatile i32 1, ptr @flag, align 4
  ret ptr null
}
"

/-- `Races/unused_read.ll` with its racing read volatile. -/
def volRead : String := unusedRead.replace "%unused = load i32" "%unused = load volatile i32"

/-- The same read as a volatile `llvm.memcpy`'s source. -/
def volCopy : String :=
  (unusedRead.replace "%unused = load i32, ptr @x, align 4"
    "%d = alloca i32, align 4\n  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr @x, i64 4, i1 true)") ++
    "\ndeclare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n"

/-- `Races/unused_read.ll` with the thread's write volatile, the racing read plain. -/
def volWrite : String := unusedRead.replace "store i32 1, ptr @x" "store volatile i32 1, ptr @x"

/-- The run under the rule is `unsupported` at a racing volatile read of kind `what`, made by the
main thread or by another, whose answer names it first (`thread 1: race rule: ...`). -/
def ruleVolUnsup (what : String) (r : Record) : Bool :=
  str? (jget (ruleOfR r) "verdict") == some "unsupported" &&
    (str? (jget (ruleOfR r) "detail")).any fun d =>
      let pat := "race rule: the read to poison is a volatile " ++ what
      d.startsWith pat || (d.startsWith "thread " && (d.splitOn (": " ++ pat)).length > 1)

#guard [Mode.det, .sched 1, .sched 3].all fun md => let r := runR flagJoin md
  r.verdict == "ret" && (racesOfR r).isEmpty && ruleRet 1 "" 0 r
#guard let r := runR volRead
  r.verdict == "ret" && (racesOfR r).length == 1 && allOn "@x" r && ruleVolUnsup "load" r
#guard let r := runR volCopy
  r.verdict == "ret" && (racesOfR r).length == 1 && ruleVolUnsup "copy" r
#guard let r := runR volWrite
  r.verdict == "ret" && (racesOfR r).length == 1 && allOn "@x" r && ruleRet 0 "done\n" 1 r

/-- **A volatile flag shared by two activations of one function** (the static exemption from the
localization refusal): two threads run `@set`, which stores the flag and reads it back, both
volatile, so a thread's read may follow its own activation's store and the other thread's. That is
the refusal of `Reg.armedForeign`, which the exemption lifts here: `@flag` has a volatile access,
so it is kept (`Module.locKept`). The record ends, and the run under the rule is `unsupported` at
the racing volatile read. -/
def flagShared : String := x86Head ++ "
@flag = dso_local global i32 0, align 4
define dso_local i32 @set() noinline {
entry:
  store volatile i32 1, ptr @flag, align 4
  %v = load volatile i32, ptr @flag, align 4
  ret i32 %v
}
define internal ptr @w(ptr noundef %p) {
entry:
  %v = call i32 @set()
  ret ptr null
}
define dso_local i32 @main() {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @w, ptr noundef null)
  %v = call i32 @set()
  %0 = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  ret i32 %v
}
"

/-- `flagShared`'s check: under each schedule the record returns 1 and the run under the rule is
`unsupported` at a racing volatile read. -/
def flagSharedOk : Bool :=
  [Mode.det, .sched 1, .sched 2, .sched 3].all fun md => let r := runR flagShared md
    r.verdict == "ret" && ruleVolUnsup "load" r

#guard flagSharedOk

/-- **`c77`'s program (`corpus/llvm-readings`) with a counted use `use` of `@G` added to `@f`'s
entry**, before any branch, where it runs in both threads. Each thread stores its id to `@G`, meets
the other at `@arrive`, then reads `@G` and returns whether it reads its own store, so `main`
returns 1 while `@G` stays shared. A use keeps `@G` (`Module.locKept`), and the registry records its
block from the module's initialisation, which runs over the registry (`Prepared.setupR`,
`WithReg.noteKept`). Without a use, the program is `c77`, whose read is refused (rule R09,
`Reg.locWhy`). -/
def keptCtl (use : String) : String := x86Head ++ "
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
define internal i32 @f(i32 %id) noinline {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
" ++ use ++ "
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}
"

-- A volatile load keeps `@G`: the record returns 1 under two schedules.
#guard [Mode.sched 1, .sched 2].all fun md =>
  let r := runFile 10000000 "t.ll" (keptCtl "  %vl = load volatile i32, ptr @G, align 4").toUTF8 md
  r.verdict == "ret" && num? r.value == some 1
-- An `atomicrmw` keeps `@G`: no race, and the run under the rule returns 1 as the record.
#guard [Mode.sched 1, .sched 2].all fun md =>
  let r := runR (keptCtl "  %u = atomicrmw add ptr @G, i32 0 seq_cst") md
  r.verdict == "ret" && num? r.value == some 1 && (racesOfR r).isEmpty && ruleRet 1 "" 0 r
-- No use (`c77`): a thread's read of `@G` is refused.
#guard [Mode.sched 1, .sched 2].all fun md =>
  let r := runFile 10000000 "t.ll" (keptCtl "").toUTF8 md
  r.verdict == "unsupported" && ((r.detail.getD "").splitOn "norecurse across threads").length > 1

/-! ## GPU launches -/

/-- Launch `src`'s kernel at `cfg` as `llvm2lean-run --gpu --launch … --races --race-rule` would,
under schedule seed `n`, the launch's other options set by `adj`. -/
def runL (src : String) (cfg : LaunchCfg) (adj : LaunchSpec → LaunchSpec := id) (n : Nat := 0) :
    Record :=
  runLaunchFile 10000000 "k.ll" src.toUTF8 (adj { cfg }) n (if n = 0 then "det" else s!"sched:{n}")
    { gpu := true } {} { races := true, rule := true }

/-- The `detail` of the run under the rule a record reports. -/
def ruleDetail (r : Record) : Option String := str? (jget (ruleOfR r) "detail")

open LLVM2Lean.Tests.IR.Concurrency.Launch (k07O2nc c12 c14)
open LLVM2Lean.Tests.IR.Concurrency.Launch.Barrier (k03O2 earlySrc splitSrc)
open LLVM2Lean.Tests.IR.Concurrency.Launch.Rule (msgSrc c21)

-- `k07` without its `contract` flags (`Launch.lean`), one group of two threads: one race, the two
-- threads' stores to `@g_counter`; no read races, so the run under the rule poisons nothing and
-- ends as the record.
#guard let r := runL k07O2nc c12 ({ · with written := true })
  r.verdict == "ret" && (racesOfR r).length == 1 && allOn "@g_counter" r &&
    (racesOfR r).all (fun e => str? (jget ((jget e "first").getD .null) "access") == some "write") &&
    ruleRet 0 "" 0 r && ruleDetail r == r.detail
-- A message read across two groups: over `Mem` the value passes; under the rule the read is
-- poisoned, and its copy, `out[1]`, is poison (`__`).
#guard let r := runL (msgSrc true false) c21
  r.verdict == "ret" && (r.detail.getD "").startsWith "buffers: 0700000007000000" &&
    (racesOfR r).length == 1 && ruleRet 0 "" 1 r &&
    (ruleDetail r).any (·.startsWith "buffers: 07000000________")
-- Branched on, the poisoned read is UB under the rule; over `Mem` the launch ends.
#guard let r := runL (msgSrc true true) c21 (n := 2)
  r.verdict == "ret" && str? (jget (ruleOfR r) "verdict") == some "ub" &&
    str? (jget (ruleOfR r) "ub_message") == some "br on poison"
-- `k03`, one group of four, `n = 4`: the barrier orders the tree's levels, so no race, and the run
-- under the rule ends as the record, with the same buffers.
#guard let r := runL k03O2 c14 ({ · with ints := [4] })
  r.verdict == "ret" && (racesOfR r).isEmpty && ruleRet 0 "" 0 r && ruleDetail r == r.detail
-- An early return before the barrier, under every schedule seed: the exit-order breach
-- (`BarFail.exit`) is `ub`, the barrier's failure as the UB message (`barRecord`).
#guard [0, 1, 2, 3].all fun n => let r := runL earlySrc c12 (n := n)
  r.verdict == "ub" && (r.ubMessage.getD "").startsWith "barrier " &&
    (r.ubMessage.getD "").endsWith ".exit)"
-- Control: threads of a group at two barrier calls, a divergence (`BarFail.diverge`), are `ub` too.
#guard [0, 1, 2, 3].all fun n => let r := runL splitSrc c12 (n := n)
  r.verdict == "ub" && (r.ubMessage.getD "").endsWith ".diverge)"

/-! ## The command line -/

#guard match parseArgs {} ["--races", "--race-rule", "a.ll"] with
  | .ok c => c.races.races && c.races.rule && c.files == #["a.ll"]
  | .error _ => false
#guard match parseArgs {} ["--race-rule", "a.ll"] with
  | .ok c => !c.races.races && c.races.rule && c.races.rounds == 6
  | .error _ => false
#guard match parseArgs {} ["--race-rule", "--race-rule-rounds", "2", "a.ll"] with
  | .ok c => c.races.rule && c.races.rounds == 2 && c.files == #["a.ll"]
  | .error _ => false
#guard match parseArgs {} ["--race-rule", "--race-rule-extension", "500", "a.ll"] with
  | .ok c => c.races.rule && c.races.extension == 500 && c.races.rounds == 6 &&
      c.files == #["a.ll"]
  | .error _ => false
#guard match parseArgs {} ["--race-rule"] with
  | .ok c => c.races.extension == ruleExtension
  | .error _ => false
#guard match parseArgs {} ["--gpu", "--launch", "1:2", "--races", "--race-rule", "a.ll"] with
  | .ok c => c.launch && c.races.races && c.races.rule
  | .error _ => false

/-! ## The heap cap reaches a launch (`runLaunchFile`'s `heapLimit`, `--max-mem`) -/

/-- One thread allocates 1000 bytes of the device heap; a null answer reaches `unreachable`. -/
def capSrc : String := LLVM2Lean.Tests.Frontend.Elab.AddrSpace.nv "
define ptx_kernel void @cap(ptr %out) {
  %p = call ptr @malloc(i64 1000)
  %z = icmp eq ptr %p, null
  br i1 %z, label %null, label %ok
null:
  unreachable
ok:
  ret void
}

declare ptr @malloc(i64)
"

/-- Launch `capSrc` on one thread under the heap cap `h`. -/
def runCap (h : Option Nat) : Record :=
  runLaunchFile 10000000 "k.ll" capSrc.toUTF8 { cfg := LLVM2Lean.Tests.IR.Concurrency.Launch.c11 } 0
    "det" { gpu := true } {} {} h

#guard (runCap none).verdict == "ret"
#guard (runCap (some 4096)).verdict == "ret"
#guard (runCap (some 100)).verdict == "ub"

end LLVM2Lean.Tests.InterpCli.Races
