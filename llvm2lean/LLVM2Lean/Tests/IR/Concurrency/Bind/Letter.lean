import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma
import LLVM2Lean.Tests.IR.Concurrency.Thread
import LLVM2Lean.Tests.IR.Concurrency.Bind.Key
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.Binding.Check
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import LLVM2Lean.IR.Concurrency.Bind.Letter
import LLVM2Lean.IR.Concurrency.Bind.Poison
import FVM.Libraries.Concurrency.Pool.Readings
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# Tests of LLVM's runs judged letter-first (`IR/Concurrency/Bind/Letter.lean`)

* **A call that is UB writes nothing before its UB** (`evalCallArgs`: every argument is checked
  and read before any write), reported by `ReportsJ (Judge.keep notWrite)` over the guessing heap,
  under SC, so by LLVM's safety judgement `ReportsJ (Judge.ubAlways notWrite notAccess p po)` too
  (`ReportsJ.ubAlways_of_keep`). Two modules, run
  over `GMem pickSC` (the runs checked by the `#guard` lines):
  - `storeSrc`: `main` calls `@h(ptr @g)`, whose parameter is `readnone`, and `@h` passes it to a
    `writable` parameter of `@w`; the store-back's write check at that call raises UB (`readnone`)
    before the store-back writes. The faulting move logs only `@g`'s liveness reads, two record
    checks' (`liveOf`, `sbStep`), and `ReportsJ (Judge.keep notWrite)` reports the UB
    (`storeBack_reportsTK`);
  - `byvalSrc`: `main` calls `@f(ptr @g, ptr @g)`, whose first parameter is `byval(i32)` and the
    second `dereferenceable(8)`; the call reads `@g` for the copy, then the second argument's check
    raises UB before the copy is made. The faulting move's events are `@g`'s liveness reads and
    the four reads (`bvStep`), which `ReportsJ (Judge.keep notWrite)` keeps (`byval_reportsTK`).
* **A silenced thread's read has values SC accepts** (`llvmSC_wcons_insert`): between `W`'s write
  of `x2` and thread `[0]`'s later write, a read of `x2` by thread `[1]` has a choice keeping the
  log consistent as a whole (`ins_read`).
* **Moves UB whatever their oracle** (`UBAlways`, by `ubAlways_of_ubMove`): the move is evaluated
  by the kernel with its thread's oracle a variable (`kernel_rfl`), under `pickSC`, which reads
  the copy whatever the oracle answers. The modules are syntax trees, each checked against the
  front end's elaboration of its text (the kernel does not run the parser). A null load
  (`null_always`) and an out-of-bounds load (`oob_always`), each failing its record check before
  it reads, so logging nothing.
* **The race rule and a read of class 1** (the IR form of the pool toy's `wprog_u`,
  `FVM/Tests/Concurrency/Pool/LetterFirst.lean`): `main` spawns `@w`, which stores `1` into the byte
  `@x`, then loads an `i16` at `@x`, one byte in bounds, one out, with no order between the two
  threads. Under the schedule that runs `@w`'s store first (`poR`), the load fails its bounds
  check before it reads (the record check before the guess, `recCheck`), so the faulting move
  logs nothing (`raceStep`). The log, with no race (the spawn orders `@x`'s initialisation before
  the store), is accepted under SC with LangRef's race rule (`race_drop_accepted`), so
  `ReportsJ (Judge.keep notWrite)` reports the UB (`race_reportsTK`), and so does
  `ReportsJ (Judge.ubAlways notWrite notAccess p po)` (`race_reportsTU`; the move is UB whatever its
  oracle, `race_always`). The faulting move has no read to drop here; the pool toy `wprog_u` is the
  test in which `Judge.ubAlways` drops the reads of a move UB whatever its oracle and so reports a
  UB that `Judge.keep` does not. Since the
  faulting move logs nothing, every reading of what a faulting move keeps judges the run alike: the
  UB is the exact verdict (`race_reportsEvery`, `ReportsEvery`,
  `FVM/Libraries/Concurrency/Pool/Readings.lean`), where the toy `wprog`'s readings differ
  (`FVM/Tests/Concurrency/Pool/Readings.lean`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.Letter

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc)
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (bSC cg_of_cgB x2 b8 wQ scM graph_eq' graphL)
open FVM.Concurrency.Check (mkG wfB evAt isRB isRB_iff)
open FVM.Memory.Binding.RaceVal (mayseeB hbRows hbOk hb_spec evs_spec mayseeB_iff
  raceB_iff)
open FVM.Memory.Binding.DRF (raceB racyAChk raceFreeA_of_check)

/-! ## Two modules whose step writes, then raises UB -/

/-- The header: x86-64, and a global `@g` holding `7`. -/
def hdr : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global i32 7, align 4
"

/-- **A store-back that fails its write check**: `@h`'s parameter is `readnone`, so the store-back
of `@w`'s `writable` argument may not read it, and its write check, which `readnone` forbids,
raises UB before the store-back writes. -/
def storeSrc : String := hdr ++ "
define void @w(ptr writable dereferenceable(4) %p) {
  ret void
}
define void @h(ptr readnone %p) {
  call void @w(ptr writable dereferenceable(4) %p)
  ret void
}
define i32 @main() {
  call void @h(ptr @g)
  ret i32 0
}"

/-- **A `byval` source read, then a later argument's check that fails** (the copy is not made):
`@g` has four bytes, the second argument asks eight. -/
def byvalSrc : String := hdr ++ "
define void @f(ptr byval(i32) align 4 %a, ptr dereferenceable(8) %b) {
  ret void
}
define i32 @main() {
  call void @f(ptr byval(i32) align 4 @g, ptr dereferenceable(8) @g)
  ret i32 0
}"

/-- A module elaborated from its text (the empty module if it does not elaborate). -/
def modOf (s : String) : Module :=
  match elaborateText s with
  | .ok m => m
  | .error _ => default

/-- The store-back module. -/
def storeM : Module := modOf storeSrc

/-- The `byval` module. -/
def byvalM : Module := modOf byvalSrc

/-- A module's `main`. -/
def mainOf (m : Module) : FnId := (m.funcs.findIdx? (·.name == "main")).getD 0

/-- The pool program of a module over the guessing heap with the sequentially consistent
choices. -/
abbrev progOf (m : Module) := tprogG (H := GMem pickSC) {} m

/-- The start of a module's run: its `main` alone; the module does not spawn. -/
def k₀Of (m : Module) :
    Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret :=
  gThreadsInit pickSC (entrySetup m (mainOf m) []) false

/-- The zero oracles, scheduled at `0`. -/
def poZ : POrc := porc fun _ => 0

/-- **`@g`'s block**: the first made (position `0`), four bytes at alignment `4`, at the start of
the main thread's arena (`arenaBase 0`). A block id encodes its fixed fields (`BlockId.ofFixed`). -/
def gB : BlockId :=
  BlockId.ofFixed 0 { size := 4, align := 4, addr := .ofNat 64 (arenaBase 0), kind := .global }

/-- Byte `i` of `@g` (block `gB`, four bytes), plain, in group `g`. -/
def gMode (g i : Nat) : ByteMode :=
  { md := .na, grp := g, acc := { blk := gB, off := 0, size := 4 }, idx := i }

/-- Byte `i` of `7` as an `i32`. -/
def sevenAt (i : Nat) : Byte := if i = 0 then .bits 7 0 else .bits 0 0

/-- **The code block at position `i`** (`allocFunc`): a defined function's or a declaration's, or
a label's (`label`), each after the module's globals. -/
def fnB (i : Nat) (label : Bool) : BlockId :=
  BlockId.ofFixed i
    { size := 0, align := 1, addr := .ofNat 64 (arenaBase 0 + 16 * i), kind := .func, label }

/-- **An allocation's marker** (`gMark`): a no-op fence naming block `b`, in the main thread's
`n`-th group. -/
def markEv (n : Nat) (b : BlockId) : Ev Event BAcc :=
  ([], .mem (.fence
    ({ md := .na, grp := grpOf 0 n, acc := { blk := b, off := 0, size := 0 }, idx := 0 }, none, none)))

/-- **The setup's markers**: the global `g`'s, then the code blocks of `nf` functions and
declarations, then of `nl` labels. -/
def setupLog (g : BlockId) (nf nl : Nat) : BLog Event :=
  markEv 0 g :: (List.range (nf + nl)).map fun j => markEv (j + 1) (fnB (j + 1) (decide (nf ≤ j)))

/-- **`@g`'s initialisation**: the setup's markers, then four plain writes of `7`'s bytes, in the
main thread's next group, at the log's length as key. -/
def initGAt (nf nl : Nat) : BLog Event :=
  setupLog gB nf nl ++ (List.range 4).map fun i =>
    ([], .mem (.write (gB, i) (sevenAt i)
      (gMode (grpOf 0 (nf + nl + 1)) i, none, some (nf + nl + 1))))

/-- **The entry of window `w` of the defined function `f`** (`Bind/LocViol.lean`), logged by thread
`t` at the frame's push of every activation of a defined function, in group `g`. -/
def fnWinEv (t : Tid) (g w f : Nat) : Ev Event BAcc :=
  (t, .mem (.fence ({ md := .na, grp := g, acc := fnWinEntryLoc w f, idx := 0 }, none, none)))

/-- **The exit of window `w`** of a defined function, logged by thread `t` in group `g`. -/
def fnWinExitEv (t : Tid) (g w : Nat) : Ev Event BAcc :=
  (t, .mem (.fence ({ md := .na, grp := g, acc := fnWinExitLoc w, idx := 0 }, none, none)))

/-- **`@h`'s window entry** (`Bind/XThread.lean`): its `readnone` parameter is rooted, so its
activation, the run's first with an id (`1`, `StG.nextAct`'s start: the module does not spawn),
logs the entry of its window at its frame's push, in the main thread's group `10`. -/
def hWin : Ev Event BAcc :=
  ([], .mem (.fence ({ md := .na, grp := grpOf 0 10, acc := winEntryLoc 1, idx := 0 }, none, none)))

/-- **The store-back module's start**: `@w`, `@h` and `main`, and their labels; then the entries of
`main`'s window (its first, function `2`) and `@h`'s (function `1`), each at its frame's push, and
`@h`'s rooted window entry. -/
def initG : BLog Event := initGAt 3 3 ++ [fnWinEv [] (grpOf 0 8) 1 2, fnWinEv [] (grpOf 0 9) 2 1, hWin]

/-- **The `byval` module's start**: `@f` and `main`, and their labels; then the entry of `main`'s
window (function `1`). -/
def initGB : BLog Event := initGAt 2 2 ++ [fnWinEv [] (grpOf 0 6) 1 1]

/-- **`@g`'s two liveness bytes read by the main thread in its group `grpOf 0 n`**, both live, from
their initial values: a record check (`liveOf`, `gLiveOf`) or an access's (`gLiveCheck`). -/
def gLive (n : Nat) : BLog Event :=
  (List.range 2).map fun j =>
    ([], .mem (.read (gB, recBase + j) recLive
      ({ md := .na, grp := grpOf 0 n, acc := { blk := gB, off := recBase, size := 2 }, idx := j },
        none, none)))

/-- **The store-back's faulting move**: `@g`'s liveness bytes read by the call's two record checks
(`liveOf`: the `dereferenceable` check, then the `writable` store check), in the main thread's
groups `11` and `12`; no write, the write check failing first. -/
def sbStep : BLog Event := gLive 11 ++ gLive 12

/-- The store-back's UB. -/
def sbWhy : String := "readnone: an access through the parameter"

/-- **The `byval` call's faulting move**: `@g`'s liveness bytes read, both live, from their initial
values, by the first argument's `dereferenceable` check (`liveOf`) and by the `byval` read's own
check (`gLiveCheck`), then four reads of `@g` from its initialisation, then `@g`'s liveness bytes
read by the second argument's `dereferenceable` check, which fails; the copy is not made. The
groups are the main thread's (`grpOf 0`) at its counts `7` to `10`. -/
def bvStep : BLog Event :=
  gLive 7 ++ gLive 8 ++
  (List.range 4).map (fun i =>
    ([], .mem (.read (gB, i) (sevenAt i) (gMode (grpOf 0 9) i, some 5, none)))) ++
  gLive 10

/-- The `byval` call's UB. -/
def bvWhy : String := "argument 1 violates dereferenceable(8): out-of-bounds access"

/-- Two logs are the same, compared as logs of the bindings' accesses. -/
def sameLog (a b : BLog Event) : Bool := a == b


/-! The compiler specialises the thread step at `GMem pickSC` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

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

-- The store-back module: four steps initialise `@g` and reach the call, whose move raises UB
-- before any write.
#guard match runN (progOf storeM) poZ 4 (0, k₀Of storeM) with
  | .ret l (.inl (4, k)) =>
    sameLog l initG && (match move (progOf storeM) poZ k .root with
      | some (.ret l' (.error (.err (.ub w)), _)) => sameLog l' sbStep && w == sbWhy
      | _ => false)
  | _ => false

-- The `byval` module: two steps initialise `@g` and reach the call, whose move reads `@g`, then
-- raises UB before the copy.
#guard match runN (progOf byvalM) poZ 2 (0, k₀Of byvalM) with
  | .ret l (.inl (2, k)) =>
    sameLog l initGB && (match move (progOf byvalM) poZ k .root with
      | some (.ret l' (.error (.err (.ub w)), _)) => sameLog l' bvStep && w == bvWhy
      | _ => false)
  | _ => false

/-- **The store-back's faulting move logs no write**: `notWrite` keeps its four liveness reads. -/
theorem sbStep_writes : (sbStep.filter Binding.notWrite).length = 4 ∧ sbStep.length = 4 := by
  decide

/-- **The `byval` call's faulting move logs no write**: `notWrite` keeps its ten reads, `@g`'s two
liveness bytes three times and its four content reads. -/
theorem bvStep_writes : (bvStep.filter Binding.notWrite).length = 10 ∧ bvStep.length = 10 := by
  decide

/-- **`ReportsJ (Judge.keep notWrite)` reports the store-back's UB** (`sbStep`): the run of the four
steps,
then the faulting move, which logs only liveness reads; SC accepts `@g`'s initialisation and
them. The hypotheses are
the run's evaluation, which the `#guard` above checks. -/
theorem storeBack_reportsTK
    {k k' : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    (h₁ : runN (progOf storeM) poZ 4 (0, k₀Of storeM) = .ret initG (.inl (4, k)))
    (h₂ : move (progOf storeM) poZ k .root = some (.ret sbStep (.error (.err (.ub sbWhy)), k'))) :
    ReportsJ (Judge.keep Binding.notWrite) bSC.wholeModel (progOf storeM) poZ (k₀Of storeM) := by
  have hr : Reach (progOf storeM) poZ (k₀Of storeM) initG k := by
    simpa [StepResultSound] using runN_sound (progOf storeM) poZ (k₀Of storeM) 0 4 _ _ h₁
  exact ⟨_, .root, .err (.ub sbWhy), rfl,
    ⟨_, .reach (.fault rfl hr.toLetterFirst.toKeep (fun _ h => by cases h) h₂ (.inr rfl)),
      List.mem_singleton_self _⟩, cg_of_cgB (by decide +kernel)⟩

/-- **`ReportsJ (Judge.keep notWrite)` reports the `byval` call's UB** (`bvStep`): its reads stay in
the judged
log, read from `@g`'s initialisation. -/
theorem byval_reportsTK
    {k k' : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    (h₁ : runN (progOf byvalM) poZ 2 (0, k₀Of byvalM) = .ret initGB (.inl (2, k)))
    (h₂ : move (progOf byvalM) poZ k .root = some (.ret bvStep (.error (.err (.ub bvWhy)), k'))) :
    ReportsJ (Judge.keep Binding.notWrite) bSC.wholeModel (progOf byvalM) poZ (k₀Of byvalM) := by
  have hr : Reach (progOf byvalM) poZ (k₀Of byvalM) initGB k := by
    simpa [StepResultSound] using runN_sound (progOf byvalM) poZ (k₀Of byvalM) 0 2 _ _ h₁
  exact ⟨_, .root, .err (.ub bvWhy), rfl,
    ⟨_, .reach (.fault rfl hr.toLetterFirst.toKeep (fun _ h => by cases h) h₂ (.inr rfl)),
      List.mem_singleton_self _⟩, cg_of_cgB (by decide +kernel)⟩

/-- **So does `ReportsJ (Judge.ubAlways notWrite notAccess p po)`, LLVM's safety judgement**
(`Module.SafeThreads`): a claim of UB-freedom under it at `pickSC` fails, as under
`ReportsJ (Judge.keep notWrite)` (there is a report). `Module.SafeThreads` itself asks it at the
redrawable picks only (`Pick.Redraw`), which `pickSC` is not. -/
example {k k' : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    (h₁ : runN (progOf storeM) poZ 4 (0, k₀Of storeM) = .ret initG (.inl (4, k)))
    (h₂ : move (progOf storeM) poZ k .root = some (.ret sbStep (.error (.err (.ub sbWhy)), k'))) :
    ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (progOf storeM) poZ) bSC.wholeModel (progOf storeM) poZ
      (k₀Of storeM) :=
  (storeBack_reportsTK h₁ h₂).ubAlways_of_keep

/-! ## A silenced thread's read has values SC accepts -/

/-- `W` (the main thread) writes `0` to `x2` at key `0`. -/
def insL₁ : BLog Event := tagAccs [] (wQ.accs [0])

/-- Thread `[0]` writes `1` to `x2` (group `1`) at key `1`. -/
def insL₂ : BLog Event := tagAccs [0] ((BReq.write scM 1 x2 [b8 1, b8 1]).accs [1])

/-- The two writes are a log the guessing memory reaches. -/
theorem ins_greaches : bSC.GReaches (insL₁ ++ insL₂) () :=
  greaches_req (sm := llvmSCModel (O := Empty)) (race := RaceRule.none) (obs := fun _ : Event => none) [0]
    (.write scM 1 x2 [b8 1, b8 1]) [1] (greaches_req [] wQ [0] .nil)

/-- **A read of `x2` by thread `[1]`, a silenced thread with no other event, inserted between the
two writes, has a choice SC accepts as a whole** (`llvmSC_wcons_insert`): it reads the
coherence-maximal write, `[0]`'s. -/
theorem ins_read :
    ∃ c, bSC.WCons (insL₁ ++ tagAccs [1] ((BReq.read scM 2 x2).accs c) ++ insL₂) :=
  llvmSC_wcons_insert (norm_of_greaches ins_greaches) (cg_of_cgB (by decide +kernel))
    (by unfold Binding.NotJoined; decide +kernel) (by decide +kernel) _

/-! ## Moves UB whatever their oracle -/

open Lean Meta Elab Tactic in
/-- **Close a closed goal `∀ xs, a = b` by `fun xs => Eq.refl a`, checked by the kernel alone**, as
`decide +kernel` closes a decidable one: here the quantifier ranges over oracles, which no decision
procedure enumerates, and the kernel evaluates the move with the oracle a variable. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let type ← instantiateMVars (← g.getType)
  if type.hasFVar || type.hasMVar then throwError "kernel_rfl: the goal must be closed"
  let val ← forallTelescope type fun xs body => do
    let some (_, a, _) := body.eq? | throwError "kernel_rfl: the goal is not an equation"
    mkLambdaFVars xs (← mkEqRefl a)
  let n ← withOptions (Elab.async.set · false) do mkAuxLemma [] type val
  g.assign (mkConst n)

/-- The configuration after `n` steps of a module's run from `k₀` under the pool oracle `po` (`k₀`
if the run does not get there). -/
def cfgAfter (m : Module) (po : POrc)
    (k₀ : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret) (n : Nat) :
    Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret :=
  match runN (progOf m) po n (0, k₀) with
  | .ret _ (.inl (_, k)) => k
  | _ => k₀

/-- A run of `n` steps that gets there ends at `cfgAfter`. -/
theorem cfgAfter_eq {m : Module} {po : POrc}
    {k₀ k : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    {n n' : Nat} {l : BLog Event} (h : runN (progOf m) po n (0, k₀) = .ret l (.inl (n', k))) :
    k = cfgAfter m po k₀ n := by
  unfold cfgAfter; rw [h]

/-- `@g` (`hdr`) as the front end elaborates it. -/
def gG : Global := { name := "g", ty := .int 32, isConst := false, init := some (.int 32 7),
                     align := some 4 }

/-- `i32 ()`. -/
def mainTy : FnTy := ⟨[], .int 32, false⟩

/-- **A load through the null pointer.** -/
def nullSrc : String := hdr ++ "
define i32 @main() {
  %v = load i32, ptr null, align 4
  ret i32 0
}"

/-- Its syntax tree. -/
def nullM : Module :=
  { globals := #[gG],
    funcs := #[{ name := "main", ty := mainTy, blocks := #[⟨none, 0, [],
      [.load (.int 32) (.const (.null 0)) 4 false], .ret (some (.const (.int 32 0))),
      none⟩] }] }

/-- **An out-of-bounds load**: an `i64` at `@g`, which has four bytes. -/
def oobSrc : String := hdr ++ "
define i32 @main() {
  %v = load i64, ptr @g, align 4
  ret i32 0
}"

/-- Its syntax tree. -/
def oobM : Module :=
  { globals := #[gG],
    funcs := #[{ name := "main", ty := mainTy, blocks := #[⟨none, 0, [],
      [.load (.int 64) (.const (.global 0 0)) 4 false], .ret (some (.const (.int 32 0))),
      none⟩] }] }

-- The syntax trees are the front end's.
#guard toString (repr nullM) == toString (repr (modOf nullSrc))
#guard toString (repr oobM) == toString (repr (modOf oobSrc))

/-- The bounds check's UB. -/
def oobWhy : String := "out-of-bounds access"

-- Each module initialises `@g`, enters `main` (its window, function `0`), then `main`'s load fails
-- its record check before it reads.
#guard match runN (progOf nullM) poZ 2 (0, k₀Of nullM) with
  | .ret l (.inl (2, k)) =>
    sameLog l (initGAt 1 1 ++ [fnWinEv [] (grpOf 0 4) 1 0]) && (match move (progOf nullM) poZ k .root with
      | some (.ret l' (.error (.err (.ub w)), _)) =>
        l'.isEmpty && w == "null pointer dereference"
      | _ => false)
  | _ => false
#guard match runN (progOf oobM) poZ 2 (0, k₀Of oobM) with
  | .ret l (.inl (2, k)) =>
    sameLog l (initGAt 1 1 ++ [fnWinEv [] (grpOf 0 4) 1 0]) && (match move (progOf oobM) poZ k .root with
      | some (.ret l' (.error (.err (.ub w)), _)) =>
        l'.isEmpty && w == oobWhy
      | _ => false)
  | _ => false

/-- **The null load is UB whatever its oracle.** -/
theorem null_always : UBAlways (progOf nullM) poZ (cfgAfter nullM poZ (k₀Of nullM) 2) .root :=
  ubAlways_of_ubMove (by kernel_rfl)

/-- **So is the out-of-bounds load.** -/
theorem oob_always : UBAlways (progOf oobM) poZ (cfgAfter oobM poZ (k₀Of oobM) 2) .root :=
  ubAlways_of_ubMove (by kernel_rfl)

/-! ## The race rule and a read of class 1 -/

/-- **`main` spawns `@w`, which stores into `@x`, and loads an `i16` at the byte `@x`.** -/
def raceSrc : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@x = global i8 0, align 1
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define ptr @w(ptr %a) {
  store i8 1, ptr @x, align 1
  ret ptr null
}
define i32 @main() {
  %t = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @w, ptr null)
  %v = load i16, ptr @x, align 1
  ret i32 0
}"

/-- `pthread_create`'s type. -/
def pcTy : FnTy := ⟨[.ptr 0, .ptr 0, .ptr 0, .ptr 0], .int 32, false⟩

/-- `main`'s call of `pthread_create`. -/
def spawnC : Call :=
  { callee := .external 0, fty := pcTy,
    args := [⟨.ptr 0, .loc 0, {}⟩, ⟨.ptr 0, .const (.null 0), {}⟩, ⟨.ptr 0, .const (.func 0), {}⟩,
      ⟨.ptr 0, .const (.null 0), {}⟩] }

/-- The race module's syntax tree. -/
def raceM : Module :=
  { globals := #[{ name := "x", ty := .int 8, isConst := false, init := some (.int 8 0),
                   align := some 1 }],
    decls := #[{ name := "pthread_create", ty := pcTy, paramAttrs := [{}, {}, {}, {}] }],
    funcs := #[{ name := "w", ty := ⟨[.ptr 0], .ptr 0, false⟩, paramAttrs := [{}],
                 blocks := #[⟨none, 0, [.ptr 0],
                   [.store (.int 8) (.const (.int 8 1)) (.const (.global 0 0)) 1 false],
                   .ret (some (.const (.null 0))), none⟩] },
               { name := "main", ty := mainTy,
                 blocks := #[⟨none, 0, [],
                   [.alloca (.int 64) 32 (.const (.int 32 1)) 8 false, .call spawnC,
                     .load (.int 16) (.const (.global 0 0)) 1 false],
                   .ret (some (.const (.int 32 0))), none⟩] }] }

#guard toString (repr raceM) == toString (repr (modOf raceSrc))

/-- The race module's start: `main` alone, in a module that spawns. -/
def k₀R : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret :=
  gThreadsInit pickSC (entrySetup raceM (mainOf raceM) []) true

/-- **The schedule**: `main` up to its call of `pthread_create`, then `@w` (the ready threads'
second) to its end, then `main` again. -/
def poR : POrc := POrc.ofList (fun _ => ([], [])) [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]

/-- **`@x`'s block**: the first made, one byte, at the start of the main thread's arena. -/
def xB : BlockId :=
  BlockId.ofFixed 0 { size := 1, align := 1, addr := .ofNat 64 (arenaBase 0), kind := .global }

/-- **`main`'s `alloca`**: the seventh block made, eight bytes at alignment `8`. -/
def aB : BlockId :=
  BlockId.ofFixed 6 { size := 8, align := 8, addr := .ofNat 64 (arenaBase 0 + 96), kind := .stack }

/-- Byte `i` of an access of `sz` bytes at `@x` (block `xB`), plain, in group `g`. -/
def xMode (g i sz : Nat) : ByteMode :=
  { md := .na, grp := g, acc := { blk := xB, off := 0, size := sz }, idx := i }

/-- **Block `b`'s two liveness bytes read by thread `t` in group `g`**, both live, from their initial
values (a store's check, `gWriteChk`). -/
def liveRdAt (t : Tid) (g : Nat) (b : BlockId) : BLog Event :=
  (List.range 2).map fun j =>
    (t, .mem (.read (b, recBase + j) recLive
      ({ md := .na, grp := g, acc := { blk := b, off := recBase, size := 2 }, idx := j }, none, none)))

/-- **The run's twelve steps**: the setup's markers (`@x`, the code of `@w`, `main` and
`pthread_create`, and the two labels), `@x`'s initialisation, the marker of `main`'s `alloca`
(block `aB`) after the entry of `main`'s window (function `1`), the spawn, the thread id written into
the `alloca` after its liveness bytes are read, then thread `[0]`: the entry of `@w`'s window
(function `0`), `@w`'s store of `1` into `@x` after its liveness bytes are read (key `13`), and the
exit of `@w`'s window: a group pairs the thread's code with its count of requests (`grpOf`). -/
def raceL : BLog Event :=
  setupLog xB 3 2 ++
  [([], .mem (.write (xB, 0) (.bits 0 0) (xMode (grpOf 0 6) 0 1, none, some 6))),
    fnWinEv [] (grpOf 0 7) 1 1, markEv 8 aB, ([], .spawn [0])] ++ liveRdAt [] (grpOf 0 9) aB ++
    (List.range 8).map (fun i => ([], .mem (.write (aB, i) (.bits (if i = 0 then 2 else 0) 0)
      ({ md := .na, grp := grpOf 0 10, acc := { blk := aB, off := 0, size := 8 }, idx := i },
        none, some 10)))) ++
    fnWinEv [0] (grpOf (Tid.enc [0]) 0) 1 0 :: liveRdAt [0] (grpOf (Tid.enc [0]) 1) xB ++
    [([0], .mem (.write (xB, 0) (.bits 1 0) (xMode (grpOf (Tid.enc [0]) 2) 0 1, none, some 13))),
      fnWinExitEv [0] (grpOf (Tid.enc [0]) 3) 1]

/-- **`main`'s faulting move**: the load's bounds check fails before it reads (`recCheck`), so
the move logs nothing. -/
def raceStep : BLog Event := []

-- The run, then the faulting move.
#guard match runN (progOf raceM) poR 12 (0, k₀R) with
  | .ret l (.inl (12, k)) =>
    sameLog l raceL && (match move (progOf raceM) poR k .root with
      | some (.ret l' (.error (.err (.ub w)), _)) => sameLog l' raceStep && w == oobWhy
      | _ => false)
  | _ => false

/-- **The partly out-of-bounds load is UB whatever its oracle.** -/
theorem race_always : UBAlways (progOf raceM) poR (cfgAfter raceM poR k₀R 12) .root :=
  ubAlways_of_ubMove (by kernel_rfl)

/-- **SC with LangRef's race rule**, races measured with RC11's happens-before over LangRef's
release sequence. -/
abbrev bR := llvmSCPoison (O := Empty) RC11.rs20 (fun _ : Event => none)

/-- **The run's log is accepted under SC with the race rule**: the spawn orders `@x`'s
initialisation before the store, so the log has no race (`llvmPoison_wcons_iff`), and SC accepts
it. -/
theorem race_drop_accepted : bR.WCons raceL := by
  have hA : (graphL raceL).RaceFreeA RC11.rs20 :=
    raceFreeA_of_check (by decide +kernel) (by decide +kernel)
  refine (llvmPoison_wcons_iff (Cat.readsEvents_init _ _ _) ?_ ?_).mpr
    (cg_of_cgB (by decide +kernel))
  · rw [graph_eq']; exact hA.raceFree
  · rw [graph_eq']; exact hA.apartFree

/-- **`ReportsJ (Judge.keep notWrite)` reports the UB of the partly out-of-bounds load** under SC
with the race
rule: its record check fails before it reads, so the faulting move logs nothing, and the judged
log is the run's (`race_drop_accepted`). The hypotheses are the run's evaluation, which the
`#guard` above checks. -/
theorem race_reportsTK
    {k k' : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    (h₁ : runN (progOf raceM) poR 12 (0, k₀R) = .ret raceL (.inl (12, k)))
    (h₂ : move (progOf raceM) poR k .root =
      some (.ret raceStep (.error (.err (.ub oobWhy)), k'))) :
    ReportsJ (Judge.keep Binding.notWrite) bR.wholeModel (progOf raceM) poR k₀R := by
  have hr : Reach (progOf raceM) poR k₀R raceL k := by
    simpa [StepResultSound] using runN_sound (progOf raceM) poR k₀R 0 12 _ _ h₁
  refine ⟨_, .root, .err (.ub oobWhy), rfl,
    ⟨_, .reach (.fault rfl hr.toLetterFirst.toKeep (fun _ h => by cases h) h₂ (.inr rfl)),
      List.mem_singleton_self _⟩, ?_⟩
  show bR.WCons (raceL ++ raceStep.filter Binding.notWrite)
  rw [show raceStep.filter Binding.notWrite = [] from rfl, List.append_nil]
  exact race_drop_accepted

/-- **`ReportsJ (Judge.ubAlways notWrite notAccess p po)` reports the UB of the partly out-of-bounds
load** under SC with the race rule:
the run, then the faulting move, which is UB whatever its oracle (`race_always`) and logs nothing,
so nothing is left to drop; the judged log is the run's (`race_drop_accepted`). The hypotheses are
the run's evaluation, which the `#guard` above checks. -/
theorem race_reportsTU
    {k k' : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    (h₁ : runN (progOf raceM) poR 12 (0, k₀R) = .ret raceL (.inl (12, k)))
    (h₂ : move (progOf raceM) poR k .root =
      some (.ret raceStep (.error (.err (.ub oobWhy)), k'))) :
    ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (progOf raceM) poR) bR.wholeModel (progOf raceM) poR k₀R := by
  have hr : Reach (progOf raceM) poR k₀R raceL k := by
    simpa [StepResultSound] using runN_sound (progOf raceM) poR k₀R 0 12 _ _ h₁
  obtain rfl := cfgAfter_eq h₁
  refine ⟨_, .root, .err (.ub oobWhy), rfl,
    ⟨_, .reach (.fault rfl hr.toLetterFirst.toKeep.ubAlways_of_keep (fun _ h => by cases h) h₂
      (.inr (.inr ⟨race_always, rfl⟩))), List.mem_singleton_self _⟩, ?_⟩
  show bR.WCons (raceL ++ raceStep.filter Binding.notAccess)
  rw [show raceStep.filter Binding.notAccess = [] from rfl, List.append_nil]
  exact race_drop_accepted

/-- **Every reading reports the UB of the partly out-of-bounds load** (`ReportsEvery`, the exact
verdict UB) under SC with the race rule: the faulting move logs nothing, so every reading of what a
faulting move keeps judges the run by its log (`reportsEvery_of_reach`), which the model accepts
(`race_drop_accepted`). The hypotheses are the run's evaluation, which the `#guard` above
checks. -/
theorem race_reportsEvery
    {k k' : Cfg (StG (GMem pickSC)) (GSh) Event (TCtlG (GMem pickSC)) Ret}
    (h₁ : runN (progOf raceM) poR 12 (0, k₀R) = .ret raceL (.inl (12, k)))
    (h₂ : move (progOf raceM) poR k .root =
      some (.ret raceStep (.error (.err (.ub oobWhy)), k'))) :
    ReportsEvery Binding.notWrite Binding.notAccess bR.wholeModel (progOf raceM) k₀R := by
  have hr : Reach (progOf raceM) poR k₀R raceL k := by
    simpa [StepResultSound] using runN_sound (progOf raceM) poR k₀R 0 12 _ _ h₁
  refine reportsEvery_of_reach hr h₂ rfl rfl ?_
  show bR.WCons (raceL ++ raceStep)
  rw [show raceStep = [] from rfl, List.append_nil]
  exact race_drop_accepted

end LLVM2Lean.Tests.IR.Concurrency.Bind.Letter
