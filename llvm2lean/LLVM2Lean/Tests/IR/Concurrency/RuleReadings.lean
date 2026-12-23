import LLVM2Lean.IR.Concurrency.Bind.RuleRun

/-!
# Tests of the race rule's readings of a faulting move (`ruleFixReadings`, `IR/Concurrency/Bind/RuleRun.lean`)

The rule's fixpoint over hand-made runs (`run P`, the reads `P` poisoned), whose logs and ends are
written out: thread `[0]` reads the byte `x` (position 0), then the main thread's faulting move,
silenced at its UB, writes `x` (position 1, its span `[1, 2)`). Nothing orders the two.

* **The readings differ** (`differ`): with nothing poisoned the run is UB; with the read poisoned
  it ends `ret 0` (the thread, reading poison, takes another path, and the main thread no longer
  faults, its write a plain one). The whole log makes the read racing, so the fixpoint poisons it
  and ends `ret 0`; dropping the faulting move's write (or its accesses) leaves the read with no
  race, so that fixpoint is the first run, UB. The verdict is `readingsdiffer`, with each
  reading's.
* **Every reading reports** (`agree`): the same runs, but with the read poisoned the run is still
  UB at the same move: the readings' fixpoints end UB alike, and the verdict stands, with the
  readings listed.
* **Nothing to drop** (`quiet`): the faulting move logs no access, so no reading is run again and
  the verdict is the whole log's, with no readings listed.
* **The position of a dropped access is kept** (`ruleAccsR`): the read keeps position 0, the
  dropped write's position is left empty.
* **Two faulting moves with accesses** (`mixed`): thread `[0]` reads `x` and `y`, then thread
  `[1]`'s faulting move writes `x` and the main thread's writes `y`. The three sampled readings
  each reach a UB fixpoint, but a reading that drops the accesses of thread `[1]`'s move (UB
  whatever its oracle) and keeps the main thread's whole (UB by what it read) poisons the read of
  `y` alone, and with it poisoned the run ends `ret 0`, a fixpoint: that reading does not report.
  The sampler does not sample such mixtures, so the verdict is `readingsdiffer`, no claim; with one
  faulting move with an access (`agree`) the verdict stands.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.RuleReadings

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-- The byte `x`: block 1, offset 0. -/
def x : AccLoc := { blk := 1, off := 0, size := 1 }

/-- Thread `[0]`'s read of `x`, plain. -/
def rdX : Ev Event LogEv := ([0], .mem (.rd .na x [.bits 0 0]))

/-- The main thread's write of `x`, plain. -/
def wrX : Ev Event LogEv := ([], .mem (.wr .na x [.bits 1 0]))

/-- The configuration the records end in: the main thread about to start, over the poisoning
heap (any one: the rule reads the verdict and the log). -/
def cfg₀ : Cfg (StG PMem) LogSh Event (TCtlG PMem) Ret := pThreadsInit [] (pure default)

/-- **A UB run**: the read, then the main thread's faulting move, which writes `x`, silenced. -/
def ubRun (spans : List (Nat × Nat)) : RRun LogSh PMem (TCtlG PMem) :=
  { record := .done #[rdX] (.error ([], .err (.ub "the faulting move")), cfg₀),
    log := #[rdX, wrX], silenced := [[]], spans }

/-- **A run that ends**: the read, then the main thread's write, no fault. -/
def okRun : RRun LogSh PMem (TCtlG PMem) :=
  { record := .done #[rdX, wrX] (.error ([], .err (.exit 0)), cfg₀), log := #[rdX, wrX] }

/-- With the read poisoned the run ends, otherwise it is UB. -/
def differRun (P : List PRead) : RRun LogSh PMem (TCtlG PMem) :=
  if P.isEmpty then ubRun [(1, 2)] else okRun

/-- With the read poisoned or not the run is UB. -/
def agreeRun (_ : List PRead) : RRun LogSh PMem (TCtlG PMem) := ubRun [(1, 2)]

/-- **The readings differ**: the whole log's fixpoint ends `ret 0`, the others' UB. -/
def differ : RuleOut := (ruleFixReadings differRun).out

#guard differ.verdict == "readingsdiffer"
#guard differ.faultAccess
#guard differ.readings ==
  [("whole", "ret"), ("without its writes", "ub"), ("without its accesses", "ub")]

-- The whole log's fixpoint alone (the reference judgement after UB, letter-first) poisons the
-- read and ends `ret 0`.
#guard (ruleFix differRun).out.verdict == "ret"
#guard (ruleFix differRun).out.poison == [0]
-- Without the faulting move's writes the first run is a fixpoint, UB.
#guard (ruleFix differRun 6 ⟨false, true⟩).out.verdict == "ub"
#guard (ruleFix differRun 6 ⟨false, true⟩).out.poison == []

/-- **Every reading reports**: each fixpoint ends UB. -/
def agree : RuleOut := (ruleFixReadings agreeRun).out

#guard agree.verdict == "ub"
#guard agree.readings == [("whole", "ub"), ("without its writes", "ub"), ("without its accesses", "ub")]

/-- **Nothing to drop**: the faulting move's span holds no access (an empty span). -/
def quiet : RuleOut := (ruleFixReadings fun _ => ubRun [(2, 2)]).out

#guard quiet.verdict == "ub"
#guard !quiet.faultAccess
#guard quiet.readings == []

-- **The position of a dropped access is kept**: dropping the write leaves the read at position 0
-- and nothing at position 1; with nothing dropped both are there.
#guard (ruleAccsR [] (ruleDrops ⟨false, true⟩ [(1, 2)]) [rdX, wrX]).map (·.pos) == [0]
#guard (ruleAccsR [] (fun _ _ => false) [rdX, wrX]).map (·.pos) == [0, 1]
#guard (ruleAccs [] [rdX, wrX]).map (·.pos) == [0, 1]
-- A read in the span is dropped only by the reading that drops the accesses.
#guard ruleDrops ⟨false, true⟩ [(0, 1)] 0 rdX == false
#guard ruleDrops Reading.unexec [(0, 1)] 0 rdX == true
#guard ruleDrops Reading.whole [(1, 2)] 1 wrX == false

/-! ## Two faulting moves with accesses -/

/-- The byte `y`: block 2, offset 0. -/
def y : AccLoc := { blk := 2, off := 0, size := 1 }

/-- Thread `[0]`'s read of `y`, plain. -/
def rdY : Ev Event LogEv := ([0], .mem (.rd .na y [.bits 0 0]))

/-- Thread `[1]`'s write of `x`, plain. -/
def wrX1 : Ev Event LogEv := ([1], .mem (.wr .na x [.bits 1 0]))

/-- The main thread's write of `y`, plain. -/
def wrY : Ev Event LogEv := ([], .mem (.wr .na y [.bits 1 0]))

/-- **A UB run with two faulting moves**: thread `[0]` reads `x` and `y`, then thread `[1]`'s
faulting move writes `x` (span `[2, 3)`) and the main thread's writes `y` (span `[3, 4)`), both
silenced. -/
def ubRun2 : RRun LogSh PMem (TCtlG PMem) :=
  { record := .done #[rdX, rdY] (.error ([1], .err (.ub "the first faulting move")), cfg₀),
    log := #[rdX, rdY, wrX1, wrY], silenced := [[1], []], spans := [(2, 3), (3, 4)] }

/-- **A run that ends with the read of `y` poisoned**: thread `[1]` no longer writes `x`, and the
main thread's write of `y` no longer faults. -/
def okRun2 : RRun LogSh PMem (TCtlG PMem) :=
  { record := .done #[rdX, rdY, wrY] (.error ([], .err (.exit 0)), cfg₀),
    log := #[rdX, rdY, wrY] }

/-- With the read of `y` poisoned and not that of `x` the run ends, otherwise it is UB. -/
def mixRun (P : List PRead) : RRun LogSh PMem (TCtlG PMem) :=
  if P.contains (1, y) && !P.contains (0, x) then okRun2 else ubRun2

/-- **Two faulting moves with accesses**: no claim. -/
def mixed : RuleOut := (ruleFixReadings mixRun).out

#guard mixed.verdict == "readingsdiffer"
#guard mixed.faultMoves == 2
#guard mixed.readings == [("whole", "ub"), ("without its writes", "ub"),
  ("without its accesses", "ub"), (readingMixName, "not sampled")]
-- Each sampled reading's fixpoint is UB: the whole log's poisons both reads, the others none.
#guard (ruleFix mixRun).out.verdict == "ub" && (ruleFix mixRun).out.poison == [0, 1]
#guard (ruleFix mixRun 6 ⟨false, true⟩).out.verdict == "ub"
#guard (ruleFix mixRun 6 ⟨false, true⟩).out.poison == []
#guard (ruleFix mixRun 6 Reading.unexec).out.verdict == "ub"
-- The mixed reading: thread `[1]`'s move without its accesses, the main thread's whole. On the
-- first run it poisons the read of `y` alone, which no sampled reading does.
#guard ruleRacy (ruleAccsR [] (ruleDrops Reading.unexec [(2, 3)]) ubRun2.log.toList) == [1]
#guard ruleRacy (ruleAccs [] ubRun2.log.toList) == [0, 1]
#guard ruleRacy (ruleAccsR [] (ruleDrops Reading.unexec [(2, 3), (3, 4)]) ubRun2.log.toList) == []
-- With that read poisoned the run ends `ret 0` and its racing read is that one: a fixpoint with no
-- UB, so that reading does not report there.
#guard (mixRun [(1, y)]).record.verdict == ("ret", 0, "")
#guard ruleRacy (ruleAccs [(1, y)] (mixRun [(1, y)]).log.toList) == [1]
-- One faulting move with an access: the readings are sampled whole, and the verdict stands.
#guard agree.faultMoves == 1

end LLVM2Lean.Tests.IR.Concurrency.RuleReadings
