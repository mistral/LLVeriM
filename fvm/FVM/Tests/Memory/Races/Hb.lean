import FVM.Libraries.Memory.Races.Hb
import FVM.Libraries.Concurrency.Model.Scope
import FVM.Tests.Concurrency.Model.Support
import FVM.Tests.Concurrency.Pool.Barrier.LateDrop
import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# Tests of `FVM.Libraries.Memory.Races.Hb`

Small runs of the clock pass over the tests' modes (`Mo`, plain at `na`;
`FVM.Tests.Concurrency.Model.Support`) and one-cell locations, each with the races the pass
finds (`hbPairs`): message passing synchronised by a release write and an acquire read, by fences
around relaxed accesses, by a release fence before an atomic write read by an acquire read, by a
release write read by an atomic read before an acquire fence, through a relaxed update between the
release write and the acquire read, by a barrier phase, by a true test of it and by a synchronising
drop; a chain through a fence that both acquires and releases (`ar`, `sc`), which acquires before
it releases (`HbThr.fence`); and the same runs with the edge removed, which race.

The language's readings (`HbCfg`), each against the default on one run:

* **A release continued in its thread** (`HbCfg.relThread`): a release write of `flag` followed by
  a relaxed write of it in the same thread, read by an acquire read, synchronises only under the
  reading; with no release before it, or with the relaxed write another thread's, it does not.
* **Acting together only when not apart** (`HbCfg.apart`): over scoped modes (`Scoped Mo`), message
  passing between two blocks of one cluster at block scope synchronises by default, and under the
  reading races on `data` and on `flag`; at cluster scope it synchronises under the reading too.
* **Fences by the kinds they order** (`HbCfg.fenceOrders`): at modes whose fences order like an
  acquire and a release fence through `orders` alone (`FO`), message passing through them races by
  default and synchronises under the reading; over the tests' orders, whose fence classifier is the
  default, the reading changes no verdict.

Last, the logs of pool runs in which a member arrives without waiting, writes, then drops
(`FVM.Tests.Concurrency.Pool.Barrier.LateDrop`): the drop counts from the next phase and is
logged there, so the write races with a read after the phase of the arrival, as it does without
the drop. Then the logs of pool runs in which a member writes and drops while the others arrive
naming a count (`FVM.Tests.Concurrency.Pool.Barrier.DropCount`): the phase whose count is named
counts no member gone, so a synchronising drop orders neither read after it, logged at that phase or
the next, and the write races with both reads, as it does with a drop that orders nothing; with no
count named, the phase counts the drop, which orders the write before both reads; and a drop
orders the reads after the first phase it counts in, not those after a phase whose count is named.
-/

open FVM.Memory.Races

namespace FVM.Tests.Memory.Races.Hb

open FVM.Concurrency
open FVM.Tests.Concurrency.Model (Mo)

/-- A label over the tests' modes, at cell locations, with cell values. -/
abbrev L := Lab Mo Nat Nat Unit

/-- An event of the run. -/
abbrev E := Ev Unit L

/-- Cells: `data` and `flag`. -/
def data : Nat := 0
def flag : Nat := 1

/-- The threads: `main` and two children. -/
def t0 : Tid := Tid.root
def t1 : Tid := t0.child 0
def t2 : Tid := t0.child 1

/-- One cell per location. -/
def cfg : HbCfg Nat := { ov := (· == ·), same := (· == ·) }

/-- The racing pairs of a run, as (thread, cell) of each access. -/
def races (evs : List E) (c : HbCfg Nat := cfg) : List ((Tid × Nat) × (Tid × Nat)) :=
  (hbPairs c (hbAccs c (fun _ _ => false) evs)).map fun (a, b) =>
    ((a.tid, (a.lab.loc?).getD 0), (b.tid, (b.lab.loc?).getD 0))

/-- `main` spawns `t1` and `t2`. -/
def spawns : List E := [(t0, .spawn t1), (t0, .spawn t2)]

/-- Message passing: `t1` writes `data`, then writes `flag` at `wm`; `t2` reads `flag` at `rm`,
then reads `data`. -/
def mp (wm rm : Mo) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .mem (.wr wm flag 1)),
    (t2, .mem (.rd rm flag 1)), (t2, .mem (.rd .na data 7))]

-- A release write read by an acquire read synchronises.
#guard races (mp .rel .acq) == []
-- Relaxed accesses do not: the plain accesses of `data` race.
#guard races (mp .rlx .acq) == [((t1, data), (t2, data))]
#guard races (mp .rel .rlx) == [((t1, data), (t2, data))]

/-- Message passing through fences: a release fence before a relaxed write of `flag`, an acquire
fence after a relaxed read of it. -/
def mpFences (relF acqF : Bool) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7))] ++
    (if relF then [(t1, .mem (.fence .rel))] else []) ++
    [(t1, .mem (.wr .rlx flag 1)), (t2, .mem (.rd .rlx flag 1))] ++
    (if acqF then [(t2, .mem (.fence .acq))] else []) ++
    [(t2, .mem (.rd .na data 7))]

-- Both fences: the release fence synchronises with the acquire fence.
#guard races (mpFences true true) == []
-- One fence missing: no synchronisation.
#guard races (mpFences false true) == [((t1, data), (t2, data))]
#guard races (mpFences true false) == [((t1, data), (t2, data))]

/-- Message passing with a fence on either side: `t1` writes `data`, then a release fence if
`relF`, then writes `flag` at `wm`; `t2` reads `flag` at `rm`, then an acquire fence if `acqF`,
then reads `data`. -/
def mpF (relF : Bool) (wm rm : Mo) (acqF : Bool) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7))] ++
    (if relF then [(t1, .mem (.fence .rel))] else []) ++
    [(t1, .mem (.wr wm flag 1)), (t2, .mem (.rd rm flag 1))] ++
    (if acqF then [(t2, .mem (.fence .acq))] else []) ++
    [(t2, .mem (.rd .na data 7))]

-- A release fence, then a relaxed write that an acquire read reads: synchronised. Without the
-- fence the relaxed write releases nothing.
#guard races (mpF true .rlx .acq false) == []
#guard races (mpF false .rlx .acq false) == [((t1, data), (t2, data))]
-- A plain write after a release fence releases nothing either, and races with the atomic read.
#guard races (mpF true .na .acq false) ==
  [((t1, flag), (t2, flag)), ((t1, data), (t2, data))]
-- A release write that a relaxed read reads, then an acquire fence: synchronised. Without the
-- fence the relaxed read acquires nothing.
#guard races (mpF false .rel .rlx true) == []
#guard races (mpF false .rel .rlx false) == [((t1, data), (t2, data))]

/-- A third child and a second flag. -/
def t3 : Tid := t0.child 2
def flag2 : Nat := 2

/-- A chain through `t2`'s fence of mode `fm`: `t1` writes `data`, then releases `flag`; `t2` reads
`flag` relaxed, fences, then writes `flag2` relaxed; `t3` acquires `flag2`, then reads `data`. -/
def chain (fm : Mo) : List E :=
  spawns ++ [(t0, .spawn t3), (t1, .mem (.wr .na data 7)),
    (t1, .mem (.wr .rel flag 1)), (t2, .mem (.rd .rlx flag 1)),
    (t2, .mem (.fence fm)), (t2, .mem (.wr .rlx flag2 1)),
    (t3, .mem (.rd .acq flag2 1)), (t3, .mem (.rd .na data 7))]

-- An `ar` or `sc` fence acquires before it releases: what `t2`'s relaxed read read is
-- in what its relaxed write releases, so `t1`'s write of `data` happens before `t3`'s read.
#guard races (chain .ar) == []
#guard races (chain .sc) == []
-- A release fence acquires nothing (and a fence that released before it acquired would release
-- the same), an acquire fence fixes nothing for the relaxed write to release: `data` races.
#guard races (chain .rel) == [((t1, data), (t3, data))]
#guard races (chain .acq) == [((t1, data), (t3, data))]

/-- An update between a release write and an acquire read: `t1` writes `data`, then a release
write of `flag`; `main` updates `flag` at mode `um`; `t2` reads the update with an acquire read,
then reads `data`. -/
def relSeq (um : Mo) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .mem (.wr .rel flag 1)),
    (t0, .mem (.upd um flag 1 2)), (t2, .mem (.rd .acq flag 2)),
    (t2, .mem (.rd .na data 7))]

-- A relaxed update passes on what the write it reads released.
#guard races (relSeq .rlx) == []
-- A plain update does not (and races with the atomic accesses of `flag`).
#guard (races (relSeq .na)).contains ((t1, data), (t2, data))

/-- A barrier phase between `t1`'s write of `data` and `t2`'s read: `t1` arrives (or drops, at
`kd`), `t2` arrives, then leaves. -/
def barRun (drop : Option DropKind) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7)),
    (match drop with
     | some kd => (t1, .drop t0 0 kd)
     | none => (t1, .arrive t0 0)),
    (t2, .arrive t0 0), (t2, .leave t0 0 (some 0)), (t2, .mem (.rd .na data 7))]

-- An arrival happens before every leave of its phase.
#guard races (barRun none) == []
-- So does a synchronising drop; an unsynchronised one orders nothing across the barrier.
#guard races (barRun (some .sync)) == []
#guard races (barRun (some .unsync)) == [((t1, data), (t2, data))]
-- With barrier edges off, the phase orders nothing.
#guard races (barRun none) { cfg with bars := false } == [((t1, data), (t2, data))]

/-- `barRun none` with `t2` arriving without waiting and then testing the phase: the test is true
with the completed phase `0` (`some 0`), or finds none (`none`); no count is named, so the test's drop
field is `m` too. -/
def testRun (m : Option Nat) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .arrive t0 0), (t2, .arrive t0 0),
    (t2, .test t0 1 m m), (t2, .mem (.rd .na data 7))]

-- A true test of a phase leaves it as a wait does: every arrival at it happens before the test.
#guard races (testRun (some 0)) == []
-- A test that finds no completed phase orders nothing.
#guard races (testRun none) == [((t1, data), (t2, data))]

/-- A meeting of rendezvous `r` between `t1`'s write of `data` and `t2`'s read: `t1` arrives at
meeting `n` (at `kd`), `t2` arrives at it, then leaves meeting `m` (`n`, or another). -/
def rdvRun (kd : DropKind) (n m : Nat) : List E :=
  let r := t0.child 5
  spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .rdv r (.meet n kd)), (t2, .rdv r (.meet n .sync)),
    (t2, .rdv r (.gathered m)), (t2, .mem (.rd .na data 7))]

-- A synchronising arrival at a meeting happens before every leave of it.
#guard races (rdvRun .sync 0 0) == []
-- An unsynchronised one orders nothing; nor does an arrival at another meeting.
#guard races (rdvRun .unsync 0 0) == [((t1, data), (t2, data))]
#guard races (rdvRun .sync 0 1) == [((t1, data), (t2, data))]
-- A meeting of a rendezvous is not a phase of a barrier with another id.
#guard races (spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .rdv (t0.child 5) (.meet 0 .sync)),
  (t2, .leave (t0.child 6) 0 (some 0)), (t2, .mem (.rd .na data 7))]) == [((t1, data), (t2, data))]
-- A quit orders nothing, whatever its kind.
#guard races (spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .rdv (t0.child 5) (.quit .sync)),
  (t2, .rdv (t0.child 5) (.gathered 0)), (t2, .mem (.rd .na data 7))]) ==
  [((t1, data), (t2, data))]
-- With barrier edges off, a meeting orders nothing.
#guard races (rdvRun .sync 0 0) { cfg with bars := false } == [((t1, data), (t2, data))]

-- Spawn and join order the child's write before the parent's read.
#guard races [(t0, .spawn t1), (t1, .mem (.wr .na data 7)), (t0, .join t1),
  (t0, .mem (.rd .na data 7))] == []
#guard races [(t0, .spawn t1), (t1, .mem (.wr .na data 7)), (t0, .mem (.rd .na data 7))] ==
  [((t1, data), (t0, data))]

-- Two atomic accesses of the exact same location do not race; with the exact-location test off
-- (every location another's extent), they do, and do not synchronise.
#guard races (mp .rel .acq) { cfg with same := fun _ _ => false } ==
  [((t1, flag), (t2, flag)), ((t1, data), (t2, data))]

/-! ## The language's readings -/

/-- The racing pairs of a run at any mode type, as (thread, cell) of each access. -/
def racesOf {Md : Type} [ModeClass Md] (evs : List (Ev Unit (Lab Md Nat Nat Unit)))
    (c : HbCfg Nat := cfg) : List ((Tid × Nat) × (Tid × Nat)) :=
  (hbPairs c (hbAccs c (fun _ _ => false) evs)).map fun (a, b) =>
    ((a.tid, (a.lab.loc?).getD 0), (b.tid, (b.lab.loc?).getD 0))

/-! ### A release continued in its thread -/

/-- A release pattern: `t1` writes `data`, then writes `flag` at `fm`, then writes it relaxed; `t2`
reads the relaxed write with an acquire read, then reads `data`. -/
def relPat (fm : Mo) : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .mem (.wr fm flag 1)),
    (t1, .mem (.wr .rlx flag 2)), (t2, .mem (.rd .acq flag 2)), (t2, .mem (.rd .na data 7))]

-- By default a release continues through updates only: the relaxed write releases nothing.
#guard races (relPat .rel) == [((t1, data), (t2, data))]
-- Continued in its thread, the release reaches the acquire read.
#guard races (relPat .rel) { cfg with relThread := true } == []
-- With no release before it, the relaxed write continues nothing.
#guard races (relPat .rlx) { cfg with relThread := true } == [((t1, data), (t2, data))]

/-- The relaxed write of `flag` is `main`'s, after `t1`'s release write. -/
def relOther : List E :=
  spawns ++ [(t1, .mem (.wr .na data 7)), (t1, .mem (.wr .rel flag 1)),
    (t0, .mem (.wr .rlx flag 2)), (t2, .mem (.rd .acq flag 2)), (t2, .mem (.rd .na data 7))]

-- Another thread's write continues no release of `t1`'s.
#guard races relOther { cfg with relThread := true } == [((t1, data), (t2, data))]

/-! ### Acting together only when not apart -/

/-- the order `o` at scope `s` (`0`: the device, `1`: a cluster, `2`: a block), from place `pl` -/
abbrev sm (o : Mo) (s : Nat) (pl : Place) : Scoped Mo := ⟨o, s, pl, 0⟩

/-- Message passing between two blocks of one cluster, the flag accessed at scope `s`: `t1`, at
place `[0, 0]`, writes `data`, then releases `flag`; `t2`, at place `[0, 1]`, acquires `flag`,
then reads `data`. -/
def mpScoped (s : Nat) : List (Ev Unit (Lab (Scoped Mo) Nat Nat Unit)) :=
  [(t0, .spawn t1), (t0, .spawn t2), (t1, .mem (.wr (sm .na 0 [0, 0]) data 7)),
    (t1, .mem (.wr (sm .rel s [0, 0]) flag 1)), (t2, .mem (.rd (sm .acq s [0, 1]) flag 1)),
    (t2, .mem (.rd (sm .na 0 [0, 1]) data 7))]

-- At block scope the flag's write and read are apart.
#guard ModeClass.apart (sm .rel 2 [0, 0]) (sm .acq 2 [0, 1])
-- By default the pass ignores scopes: the flag synchronises.
#guard racesOf (mpScoped 2) == []
-- Reading apartness, the flag's accesses act apart: they race, and synchronise nothing.
#guard racesOf (mpScoped 2) { cfg with apart := true } ==
  [((t1, flag), (t2, flag)), ((t1, data), (t2, data))]
-- At cluster scope they act together.
#guard racesOf (mpScoped 1) { cfg with apart := true } == []

/-! ### Fences by the kinds they order -/

/-- The tests' orders, and two fences that order through `orders` alone, neither releasing nor
acquiring: `rAcq` orders the reads before it with every access after it, `rRel` every access
before it with the writes after it. -/
inductive FO where
  | o (m : Mo)
  | rAcq
  | rRel

instance : ModeClass FO where
  atomic | .o m => ModeClass.atomic m | _ => true
  rel | .o m => ModeClass.rel m | _ => false
  acq | .o m => ModeClass.acq m | _ => false
  sc | .o m => ModeClass.sc m | _ => false
  orders
    | .o m, k, k' => ModeClass.orders m k k'
    | .rAcq, k, k' => k == .read && k'.isMemory
    | .rRel, k, k' => k.isMemory && k' == .write

/-- Message passing through the two fences around relaxed accesses of `flag`. -/
def mpFO : List (Ev Unit (Lab FO Nat Nat Unit)) :=
  [(t0, .spawn t1), (t0, .spawn t2), (t1, .mem (.wr (.o .na) data 7)), (t1, .mem (.fence .rRel)),
    (t1, .mem (.wr (.o .rlx) flag 1)), (t2, .mem (.rd (.o .rlx) flag 1)),
    (t2, .mem (.fence .rAcq)), (t2, .mem (.rd (.o .na) data 7))]

-- By default a fence orders by `acq` and `rel`: these order nothing, and `data` races.
#guard racesOf mpFO == [((t1, data), (t2, data))]
-- By the kinds they order, the fences synchronise.
#guard racesOf mpFO { cfg with fenceOrders := true } == []

-- Over the tests' orders, whose fence classifier is the default, the reading changes no verdict.
#guard races (mpFences true true) { cfg with fenceOrders := true } == []
#guard races (mpFences false true) { cfg with fenceOrders := true } == [((t1, data), (t2, data))]
#guard races (chain .ar) { cfg with fenceOrders := true } == []
#guard races (chain .rel) { cfg with fenceOrders := true } == [((t1, data), (t3, data))]

/-- **Over modes with the default fence classifier whose sequentially consistent modes acquire, a
fence acquires by the kinds it orders as by `acq`.** -/
example (m : Mo) : ({ cfg with fenceOrders := true }).fenceAcq m = ModeClass.acq m :=
  HbCfg.fenceAcq_eq_of_orders _ (fun _ _ _ => rfl)
    (fun m h => by cases m <;> simp_all [ModeClass.sc, ModeClass.acq]) m

/-- **At the default readings, a fence acquires as its mode does, and no two accesses act
apart.** -/
example (m : Mo) (l l' : L) : cfg.fenceAcq m = ModeClass.acq m ∧ cfg.apartL l l' = false :=
  ⟨cfg.fenceAcq_default rfl m, cfg.apartL_default rfl l l'⟩

/-- **The named default readings are what the field defaults give.** -/
example : HbCfg.default (X := Nat) (· == ·) (· == ·) = cfg := rfl

/-- **At the default readings, a fence releases as its mode does.** -/
example (m : Mo) : cfg.fenceRel m = ModeClass.rel m := cfg.fenceRel_default rfl m

/-- **At the default readings, a write releases what its thread releases itself.** -/
example (s : HbRun Mo Nat Nat Unit) (m : Mo) :
    (s.access cfg (fun _ _ => false) t1 (.wr m data 1)).accs.head?.map (·.rel) =
      some (((s.tick t1).get t1).release m []) :=
  HbRun.access_default rfl _ s t1 m data 1

/-! ## A drop after an arrival, in pool runs -/

section LateDrop
open FVM.Tests.Concurrency.Pool.Barrier.LateDrop (logOf early)

/-- A toy pool event as a labelled one: `out 1` writes `data`, any other `out` reads it; the barrier
and thread events carry over. -/
def toLab : Ev Nat Unit → List E
  | (i, .ev 1) => [(i, .mem (.wr .na data 7))]
  | (i, .ev _) => [(i, .mem (.rd .na data 7))]
  | (i, .spawn t kd) => [(i, .spawn t kd)]
  | (i, .join t) => [(i, .join t)]
  | (i, .arrive b n kd nd) => [(i, .arrive b n kd nd)]
  | (i, .leave b n d) => [(i, .leave b n d)]
  | (i, .drop b n kd) => [(i, .drop b n kd)]
  | _ => []

/-- The number of racing pairs along the pool run under the schedule `sch`. -/
def lateRaces (sch : List Nat) (arr dr : Bool) : Option Nat :=
  (logOf sch arr dr).map fun l => (races (l.flatMap toLab)).length

-- The child arrives without waiting, writes, and drops before the main thread arrives (`early`):
-- the drop is logged at phase `1`, and the write races with the main thread's read after phase `0`,
-- which completes on the two arrivals, as it does without the drop. Logged at phase `0`, the drop
-- would order the write before the read, and the race would be lost.
#guard lateRaces early true false == some 1
#guard lateRaces early true true == some 1
#guard lateRaces [] true true == some 1
-- A drop by a member that has not arrived counts in phase `0` and orders the write before the read.
#guard lateRaces early false true == some 0
#guard lateRaces [] false true == some 0

end LateDrop

/-! ## A drop at a phase whose count an arrival names, in pool runs -/

section DropCount
open FVM.Tests.Concurrency.Pool.Barrier.DropCount (endOf dropAfter)

/-- The number of racing pairs along the pool run under the schedule `sch`, if it ends without a
fault, with a drop of kind `kd` (none for `none`); `T1` and `T2` first arrive naming `n1` and `nd`
(by default `2`), then make the arrivals `more`, each followed by a read; `T0` arrives without
waiting before its write when `arr` (`FVM.Tests.Concurrency.Pool.Barrier.DropCount`). -/
def countRaces (sch : List Nat) (kd : Option DropKind) (nd n1 : Option Nat := some 2)
    (more : List (Option Nat) := []) (arr : Bool := false) : Option Nat :=
  (endOf sch kd nd false n1 more arr).bind fun p =>
    if p.2.isNone then some (races (p.1.flatMap toLab)).length else none

-- The members arrive naming `2`: phase `0` completes on their arrivals and counts no member gone,
-- so a synchronising drop orders neither read, whether it is logged at phase `0` (before the second
-- arrival, `[]`) or at phase `1` (after it, `dropAfter`): the write races with both reads, as with
-- a drop that orders nothing, or none.
#guard countRaces dropAfter (some .sync) == some 2
#guard countRaces [] (some .sync) == some 2
#guard countRaces dropAfter (some .unsync) == some 2
#guard countRaces [] (some .unsync) == some 2
#guard countRaces dropAfter none == some 2
-- No count named (`Counted`): phase `0` counts `T0` gone and waits for its drop, which orders the
-- write before both reads.
#guard countRaces [] (some .sync) none none == some 0
#guard countRaces dropAfter (some .sync) none none == some 0
#guard countRaces [] (some .unsync) none none == some 2
-- The first phase the drop counts in (`FirstCounting`): `T1` and `T2` name `2` at phase `0`, read,
-- then arrive at phase `1` naming no count and read again. Phase `1` counts `T0` gone, so the drop
-- orders the second reads, not the first: two races, against four with a drop that orders nothing.
#guard countRaces [] (some .sync) (more := [none]) == some 2
#guard countRaces dropAfter (some .sync) (more := [none]) == some 2
#guard countRaces [] (some .unsync) (more := [none]) == some 4
-- `T0` arrives at phase `0` without waiting, writes, and drops, logged at phase `1`, whose count
-- `T1` and `T2` name: the drop first counts at phase `2`, and orders only the reads after it.
#guard countRaces [] (some .sync) none none [some 2, none] true == some 4
#guard countRaces [] (some .unsync) none none [some 2, none] true == some 6

end DropCount

end FVM.Tests.Memory.Races.Hb
