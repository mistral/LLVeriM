import FVM.Libraries.Memory.Races.Hb
import FVM.Libraries.Memory.WeakModels.RC11
import FVM.Tests.Concurrency.Model.Support

/-!
# The clock pass against RC11's happens-before

On every run of a family of small runs, read as sequentially consistent, the clock pass
(`FVM.Libraries.Memory.Races.Hb`: `hbAccs`, `HbRec.hb`) at its default readings (`HbCfg`) relates
the same events as RC11's happens-before (`FVM.Memory.WeakModels.RC11.hb`) with the release sequence
`RC11.rs20`, on the run's graph: for every two events of the run, accesses and fences, the earlier
happens before the later for the pass exactly when it does for RC11, and the later never happens
before the earlier for RC11 (`agree`).

* **The graph of a run** (`build`, `graph`): each thread's operations in program order; a read reads
  the latest write to its location before it in the run, or none if there is none (a sourceless
  read, which the pass reads as reading nothing too); a write writes a value of its own, an update
  does both; coherence is the run order of each location's writes. RC11's happens-before is
  evaluated on it by the checker's rows of bits, its closures checked (`Check.evB`, `modelHb`).
* **The release sequence is `rs20`.** By default the pass's write releases its thread's clock if it
  releases, its last release fence's if it is atomic, and an update also passes on what the write it
  reads released (`HbThr.release`, `HbRun.access`); no write continues its own thread's earlier
  release (`HbCfg.relThread` off). That is an atomic write followed by chains of updates, each
  reading the one before, `rs20`. RC11's `rs11` also continues a release through its thread's
  later atomic writes to the location, as the reading `HbCfg.relThread` does: on the run that tells
  the two sequences apart, the default agrees with `rs20` only, the reading with `rs11` only
  (`rsRun`).
* **The family**, 14034 runs: every run of two threads with one operation each, over two
  locations, every mode and every kind of operation (`oneEach`, 1806 runs); every run of two threads
  with two operations and one (`twoOne`, 8232 runs), over one location, one operation per class of
  what the two sides read of it (`reps`); every run of two threads with two operations each over
  one location, at relaxed, release and acquire reads, writes and fences (`twoTwo`, 3996 runs).
  Runs that differ only by the names of their threads are run once: neither side reads a thread's
  name but to tell threads apart.
* **One difference: plain updates** (`plainUpd`: a release write, then a plain update in its thread,
  read by an acquire read in another). RC11's release sequences continue through every update
  (`(rfS ; [U])*`), the pass's only through atomic ones (a plain write or update releases nothing,
  `HbThr.release`), so RC11 orders the release write before the read and the pass does not. The
  pass follows C++20, whose release sequence continues through atomic read-modify-write operations
  only ([intro.races]/5); RC11's read-modify-writes are all atomic, so a plain update is outside it.
  `twoOne` leaves plain updates out; `plainUpdRuns` checks the runs it leaves out against `rs20`
  with atomic updates only (`rs20A`), which the pass agrees with.
* **The reading `HbCfg.relThread`** agrees with `rs11` on the runs of `twoOne` where the first
  thread writes twice (`relRuns`; on the others neither continues a release in a thread). With a
  third thread they differ (`relThread3`): the reading continues a release through another thread's
  update and that thread's later write, where `rs11`, like the C11 and C++11 release sequence, stops
  at a write that is neither the releasing thread's nor an update.

**Left out.** The initialising thread, on most runs. With it, a read with no write before it in the
run reads the initial release write instead of nothing, which changes its reads-from and the release
sequences it acquires from; the thread's own events (the initial writes, the spawns) are not
compared. It costs four times a run's rows, so only a sample is checked with it: every 27th run of
`twoOne` (305 runs) agrees as well; `oneEach` and `twoTwo` are checked without it. Joins, unordered
spawns, detaches, barrier phases and drops, which both sides have (`HbRun.step`; the graph's program
order) and which order threads without memory; reads that the pass marks as reading nothing
(`noSrc`). The readings `HbCfg.apart` (no two of the tests' modes are apart) and `HbCfg.fenceOrders`
(at the tests' modes, whose fence classifier is the default one, it is the default,
`HbCfg.fenceAcq_eq_of_orders`).
-/

open FVM.Memory.Races FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Races.HbModel

open FVM.Concurrency FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model (Mo)

/-- A label over the tests' modes, at natural-number locations, with natural-number values. -/
abbrev L := Lab Mo Nat Nat Empty

/-- An operation of a test thread, its values left out: the run's reading fills them in. -/
inductive Op where
  /-- a read of location `x` -/
  | rd (m : Mo) (x : Nat)
  /-- a write to location `x` -/
  | wr (m : Mo) (x : Nat)
  /-- an update of location `x` -/
  | upd (m : Mo) (x : Nat)
  /-- a fence -/
  | fence (m : Mo)
  deriving DecidableEq, Repr

/-- A run: the operations of threads `1` to `3`, in the order they run, each with its thread. -/
abbrev Run := List (Nat × Op)

/-- The locations, `x` (`0`) and `y` (`1`). -/
def locs : List Nat := [0, 1]

/-- **The run read as sequentially consistent**, built one operation at a time: each thread's labels
so far (thread `0` the initialising one, threads `1` to `3` the run's), the reads-from pairs
(reader, write), and per location its writes in run order, with the value each writes. -/
structure Sc where
  /-- The labels of threads `0` to `3`. -/
  thr : List (List L)
  /-- The reads-from pairs (reader, write). -/
  rf : List (Eid × Eid) := []
  /-- Per location, its writes in run order, with the value each writes. -/
  ws : List (Nat × List (Eid × Nat))

namespace Sc

/-- **The start of a run**: with `init`, thread `0` writes `0` to each location with a release write
and spawns threads `1` to `3`, as the litmus tests' initialising thread does; without it, thread `0`
has no event and no location has a write. -/
def start (init : Bool) : Sc :=
  if init then
    { thr := [locs.map (fun x => .wr .rel x 0) ++ [.spawn 1, .spawn 2, .spawn 3], [], [], []],
      ws := locs.map fun x => (x, [(⟨0, x⟩, 0)]) }
  else { thr := [[], [], [], []], ws := locs.map ((·, [])) }

/-- The latest write to `x`, and its value; `none` if `x` has none yet. -/
def latest (s : Sc) (x : Nat) : Option (Eid × Nat) :=
  ((s.ws.find? (·.1 == x)).map (·.2)).getD [] |>.getLast?

/-- Thread `t` appends label `l`. -/
def push (s : Sc) (t : Nat) (l : L) : Sc :=
  { s with thr := s.thr.set t (s.thr.getD t [] ++ [l]) }

/-- The name the next event of thread `t` gets. -/
def next (s : Sc) (t : Nat) : Eid := ⟨t, (s.thr.getD t []).length⟩

/-- The next event of thread `t` reads from the latest write to `x`, if there is one. -/
def readX (s : Sc) (t x : Nat) : Sc :=
  match s.latest x with
  | some (w, _) => { s with rf := (s.next t, w) :: s.rf }
  | none => s

/-- The value the latest write to `x` wrote, `0` if none. -/
def val (s : Sc) (x : Nat) : Nat := ((s.latest x).map (·.2)).getD 0

/-- `e` writes `v` to `x`, after every write to `x` so far. -/
def addW (s : Sc) (x : Nat) (e : Eid) (v : Nat) : Sc :=
  { s with ws := s.ws.map fun p => if p.1 == x then (x, p.2 ++ [(e, v)]) else p }

/-- **One operation**, the `k`-th of the run, by thread `t`: a read reads the latest write to its
location (none if there is none), a write writes `k + 1`, an update does both. -/
def step (s : Sc) (k t : Nat) : Op → Sc
  | .rd m x => (s.readX t x).push t (.rd m x (s.val x))
  | .wr m x => (s.push t (.wr m x (k + 1))).addW x (s.next t) (k + 1)
  | .upd m x => ((s.readX t x).push t (.upd m x (s.val x) (k + 1))).addW x (s.next t) (k + 1)
  | .fence m => s.push t (.fence m)

/-- The coherence pairs: per location, each write before every later one. -/
def co (s : Sc) : List (Eid × Eid) :=
  s.ws.flatMap fun (_, l) =>
    (List.range l.length).flatMap fun i =>
      ((l.drop (i + 1)).map fun (b, _) => ((l.getD i (⟨0, 0⟩, 0)).1, b))

end Sc

/-- The run read as sequentially consistent from `Sc.start init`, and the name of each of its
events, in run order. -/
def build (init : Bool) (r : Run) : Sc × List Eid :=
  ((List.range r.length).zip r).foldl
    (fun (s, es) (k, t, o) => (s.step k t o, es ++ [s.next t])) (Sc.start init, [])

/-- **The graph of a run**: its threads, the reads-from and coherence of its reading. -/
def graph (s : Sc) : Graph Mo Nat Nat Empty := mkG s.thr s.rf s.co

/-- **RC11's happens-before on the graph of a run**, with release sequence `rs`, as rows of bits
over the graph's events, with the closure checks (`Check.evB`). -/
def modelHb (rs : RE Mo Nat Nat Empty) (s : Sc) : List Nat × Bool :=
  let G := graph s
  evB G G (coOf s.co) G.events (RC11.hb rs)

/-- The clock pass's thread of graph thread `t`: `0` the root, `t + 1` its child `t`. -/
def tidOf (t : Nat) : Tid := if t = 0 then Tid.root else Tid.root.child (t - 1)

/-- **The run as the pass reads it**: thread `0`'s events, its spawns synchronising, then the run's
operations, with the labels of its reading. -/
def passRun (s : Sc) (es : List Eid) : List (Ev Unit L) :=
  ((s.thr.getD 0 []).map fun l => match l with
    | .spawn u _ => (Tid.root, .spawn (tidOf u))
    | l => (Tid.root, .mem l)) ++
  es.map fun e => (tidOf e.tid, .mem ((s.thr.getD e.tid []).getD e.idx (.fence .na)))

/-- One cell per location. -/
def cfg : HbCfg Nat := { ov := (· == ·), same := (· == ·) }

/-- Every pair of an element of `l` and a later one. -/
def later {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ later as

/-- **The pass and the model on a run**: for every two of its events, the earlier and the later,
whether the earlier happens before the later for the pass and for RC11 with release sequence `rs`,
and whether the later happens before the earlier for RC11; then whether RC11's closures are
checked and the pass kept one record per event. -/
def compare (init : Bool) (rs : RE Mo Nat Nat Empty) (c : HbCfg Nat) (r : Run) :
    List ((Eid × Eid) × Bool × Bool × Bool) × Bool :=
  let (s, es) := build init r
  let G := graph s
  let (m, ok) := modelHb rs s
  let recs := (hbAccs c (fun _ _ => false) (passRun s es)).drop (if init then locs.length else 0)
  let pts := recs.zip (es.map fun e => (e, G.events.idxOf e))
  ((later pts).map fun ((a, e, i), (b, f, j)) => ((e, f), a.hb b, bget m i j, bget m j i),
    ok && recs.length == es.length)

/-- **The pass and the model agree on a run** (`compare`): the earlier happens before the later
for both or for neither, the later never before the earlier, and the checks pass. -/
def agree (init : Bool) (rs : RE Mo Nat Nat Empty) (c : HbCfg Nat) (r : Run) : Bool :=
  let (ps, ok) := compare init rs c r
  ok && ps.all fun (_, p, m, back) => p == m && !back

/-- The pass's answer and RC11's, with release sequence `rs`, to whether the `i`-th event of the run
happens before its `j`-th. -/
def sides (rs : RE Mo Nat Nat Empty) (c : HbCfg Nat) (r : Run) (i j : Nat) : Bool × Bool :=
  let (s, es) := build false r
  let G := graph s
  let (m, _) := modelHb rs s
  let recs := hbAccs c (fun _ _ => false) (passRun s es)
  let ix (k : Nat) : Nat := G.events.idxOf (es.getD k ⟨0, 0⟩)
  match recs[i]?, recs[j]? with
  | some a, some b => (a.hb b, bget m (ix i) (ix j))
  | _, _ => (false, false)

/-! ## The release sequence of the default reading -/

/-- `x := 1` with release then `x := 2` relaxed in one thread, read by an acquire read in another:
the release write synchronises with the read under `rs11` (the relaxed write continues it in its
thread), not under `rs20`. -/
def rsRun : Run := [(1, .wr .rel 0), (1, .wr .rlx 0), (2, .rd .acq 0)]

/-- The reading `HbCfg.relThread` on. -/
def cfgRel : HbCfg Nat := { cfg with relThread := true }

-- The default pass: no synchronisation, as `rs20`; `rs11` has it.
#guard sides RC11.rs20 cfg rsRun 0 2 == (false, false)
#guard sides RC11.rs11 cfg rsRun 0 2 == (false, true)
-- The reading: synchronisation, as `rs11`.
#guard sides RC11.rs11 cfgRel rsRun 0 2 == (true, true)
#guard agree false RC11.rs20 cfg rsRun && agree false RC11.rs11 cfgRel rsRun
#guard !agree false RC11.rs11 cfg rsRun && !agree false RC11.rs20 cfgRel rsRun

/-! ## The family -/

/-- The tests' modes. -/
def modes : List Mo := [.na, .rlx, .acq, .rel, .ar, .sc]

/-- Every operation over the locations `xs` and the modes `ms`. -/
def ops (xs : List Nat) (ms : List Mo) : List Op :=
  xs.flatMap (fun x => ms.flatMap fun m => [.rd m x, .wr m x, .upd m x]) ++ ms.map .fence

/-- **What the pass and RC11's happens-before read of an operation**: its kind and location, and of
its mode, for a read whether it is atomic and acquires, for a write whether it is atomic and
releases, for an update all three, for a fence whether it releases and acquires. Neither side reads
whether a mode is sequentially consistent (`HbThr`, `HbRun.access`; `RC11.sw`, `RC11.rs20`). -/
def key : Op → Nat × Nat × List Bool
  | .rd m x => (0, x, [ModeClass.atomic m, ModeClass.acq m])
  | .wr m x => (1, x, [ModeClass.atomic m, ModeClass.rel m])
  | .upd m x => (2, x, [ModeClass.atomic m, ModeClass.rel m, ModeClass.acq m])
  | .fence m => (3, 0, [ModeClass.rel m, ModeClass.acq m])

/-- The first operation of `os` of each class (`key`). -/
def reps (os : List Op) : List Op :=
  os.foldl (fun acc o => if acc.any (key · == key o) then acc else acc ++ [o]) []

/-- Whether an operation is a plain update. -/
def plainUpd? : Op → Bool
  | .upd .na _ => true
  | _ => false

-- One operation per class, over `x`: reads `na`, `rlx`, `acq`; writes `na`, `rlx`, `rel`;
-- updates `na`, `rlx`, `acq`, `rel`, `ar`; fences `na`, `acq`, `rel`, `ar`.
#guard (reps (ops [0] modes)).length == 15

/-- Every interleaving of two lists. -/
def interleave {α : Type} : List α → List α → List (List α)
  | [], bs => [bs]
  | as, [] => [as]
  | a :: as, b :: bs =>
    (interleave as (b :: bs)).map (a :: ·) ++ (interleave (a :: as) bs).map (b :: ·)

/-- Every run of program `p` as thread `1` and `q` as thread `2`. -/
def runsOf (p q : List Op) : List Run := interleave (p.map (1, ·)) (q.map (2, ·))

/-- The programs of two operations from `os`. -/
def pairs (os : List Op) : List (List Op) := os.flatMap fun a => os.map fun b => [a, b]

/-- **Two threads, one operation each**, over `x` and `y`, every mode and kind: each pair of
operations once. -/
def oneEach : List Run :=
  let os := ops locs modes
  (List.range os.length).flatMap fun i =>
    (os.drop i).flatMap fun b => runsOf [os.getD i (.fence .na)] [b]

/-- **Two threads, two operations and one**, over `x`, one operation per class (`reps`), plain
updates left out (`plainUpd`). -/
def twoOne : List Run :=
  let os := (reps (ops [0] modes)).filter (!plainUpd? ·)
  (pairs os).flatMap fun p => os.flatMap fun b => runsOf p [b]

/-- **Two threads, two operations each**, over `x`, at relaxed, release and acquire reads, writes
and fences: each pair of programs once. -/
def twoTwo : List Run :=
  let ps := pairs [.rd .rlx 0, .rd .acq 0, .wr .rlx 0, .wr .rel 0, .fence .rel, .fence .acq]
  (List.range ps.length).flatMap fun i =>
    (ps.drop i).flatMap fun q => runsOf (ps.getD i []) q

#guard oneEach.length == 1806 && twoOne.length == 8232 && twoTwo.length == 3996

#guard oneEach.all (agree false RC11.rs20 cfg)
#guard twoOne.all (agree false RC11.rs20 cfg)
#guard twoTwo.all (agree false RC11.rs20 cfg)

-- With the initialising thread, on every 27th run of `twoOne`, the same.
#guard ((List.range 305).filterMap fun i => twoOne[i * 27]?).all (agree true RC11.rs20 cfg)

/-! ## Plain updates -/

/-- `x := 1` with release, then a plain update of `x`, in one thread, read by an acquire read in
another: RC11's release sequence continues through the update, the pass's does not. -/
def plainUpd : Run := [(1, .wr .rel 0), (1, .upd .na 0), (2, .rd .acq 0)]

#guard sides RC11.rs20 cfg plainUpd 0 2 == (false, true)
#guard sides RC11.rs11 cfg plainUpd 0 2 == (false, true)

/-- **`rs20` with atomic updates**: an atomic write, then chains of atomic updates, each reading the
one before; the release sequence of C++20, whose read-modify-write operations are atomic. -/
def rs20A : RE Mo Nat Nat Empty :=
  .seq (.filt fun l => l.isW && l.md ModeClass.atomic)
    (.star (.seq .rfS (.filt fun l => l.isU && l.md ModeClass.atomic)))

/-- The runs `twoOne` leaves out: those with a plain update. -/
def plainUpdRuns : List Run :=
  let os := reps (ops [0] modes)
  (pairs os).flatMap fun p => os.flatMap fun b =>
    if (b :: p).any plainUpd? then runsOf p [b] else []

#guard sides rs20A cfg plainUpd 0 2 == (false, false)
#guard plainUpdRuns.length == 1893 && plainUpdRuns.all (agree false rs20A cfg)

/-! ## The reading `HbCfg.relThread` against `rs11` -/

/-- Whether an operation writes. -/
def writes? : Op → Bool
  | .wr .. | .upd .. => true
  | _ => false

/-- The runs of `twoOne` whose first thread writes twice: the others are runs where neither the
reading nor `rs11` continues a release in a thread, so they are `twoOne`'s checks again. -/
def relRuns : List Run :=
  twoOne.filter fun r => (r.filter (·.1 == 1)).all (writes? ·.2)

#guard relRuns.length == 2058 && relRuns.all (agree false RC11.rs11 cfgRel)

/-- `x := 1` with release in thread `1`; thread `2` updates `x` relaxed, reading it, then writes `x`
relaxed; thread `3` reads that write with acquire. Under `rs11` the release sequence of `x := 1`
stops at thread `2`'s write, which is neither thread `1`'s nor an update; the reading
`HbCfg.relThread` continues through it what the update passed on. -/
def relThread3 : Run := [(1, .wr .rel 0), (2, .upd .rlx 0), (2, .wr .rlx 0), (3, .rd .acq 0)]

#guard sides RC11.rs11 cfgRel relThread3 0 3 == (true, false)
#guard sides RC11.rs20 cfg relThread3 0 3 == (false, false)

end FVM.Tests.Memory.Races.HbModel
