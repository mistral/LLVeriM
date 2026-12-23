import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# The support of the tests of a synchronising drop at a phase whose count an arrival names

The language (the barrier toy's, with a wait on a cell), the program of three members (`T1`, `T0`,
`T2`) and the helpers that read a run's log and enumerate its interleavings, shared by the parts of
`FVM.Tests.Concurrency.Pool.Barrier.DropCount`.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.Pool.Toy (acc mem₀ orc Runs)

/-! ## The language: the barrier toy's, with a wait on a cell -/

/-- The instructions: a store, a spawn, a barrier's creation (not strict, no exit order), an
arrival as `opt` asks, a drop of kind `kd`, a wait until cell `x` is not `0`, an output. -/
inductive WIns where
  | st (x v : Nat)
  | spawn (r : Nat) (code : List WIns)
  | bnew (r n : Nat)
  | arrive (b : Nat) (opt : ArrOpt := {})
  | drop (b : Nat) (kd : DropKind)
  | waitNz (x : Nat)
  | out (v : Nat)

/-- A thread's control: its program, its program counter, its registers. -/
structure WCtl where
  code : List WIns
  pc : Nat := 0
  regs : List Nat := [0, 0, 0, 0]

def WCtl.next (c : WCtl) : WCtl := { c with pc := c.pc + 1 }
def WCtl.set (c : WCtl) (r v : Nat) : WCtl := { c with regs := c.regs.set r v }
def WCtl.get (c : WCtl) (r : Nat) : Nat := c.regs.getD r 0

/-- Whether cell `x` of block `0` holds a value other than `0`. -/
def nz (x : Nat) (m : TM) : Bool :=
  match TOp.run (.load (0, x)) m with
  | .ok (v, _) => v != 0
  | .error _ => false

/-- One instruction, one pool step; `waitNz x` blocks until cell `x` is not `0` (`Wait.cond`, no
event). -/
def wstep (_ : Tid) (c : WCtl) : SemM TErr TM Nat (Next TM TM WCtl Nat) :=
  match c.code[c.pc]? with
  | none => pure (.done 0)
  | some (.st x v) => do acc (.store (0, x) v); pure (.cont c.next)
  | some (.spawn r code) => do
      let s ← get
      pure (.spawn { code, regs := c.regs } s fun n => c.next.set r n.enc)
  | some (.bnew r n) => pure (.block (.bar (.new n false (fun b => c.next.set r b.enc) false)))
  | some (.arrive b opt) => pure (.block (.bar (.arrive (Tid.dec (c.get b)) [0] c.next opt)))
  | some (.drop b kd) => pure (.block (.bar (.drop (Tid.dec (c.get b)) kd c.next)))
  | some (.waitNz x) => pure (.block (.cond (nz x) c.next))
  | some (.out v) => do SemM.emit v; pure (.cont c.next)

def wprog : Prog TM TM TErr Nat WCtl Nat Unit := { L := Lens.self TM, step := wstep }

def wstart (code : List WIns) : Cfg TM TM Nat WCtl Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run { code } }] }

/-! ## The program -/

/-- `T0`: with `arr`, arrive at phase `0` without waiting, naming no count; write `x` (`out 1`),
then drop with a drop of kind `kd` (no drop for `none`); with `fl`, then set the flag relaxed
(`out 3`, and the store that `T2` waits for). -/
def t0Code (kd : Option DropKind) (fl : Bool) (arr : Bool := false) : List WIns :=
  (if arr then [.arrive 0 { wait := false }] else []) ++
    [.out 1] ++ (match kd with | some k => [.drop 0 k] | none => []) ++
    if fl then [.out 3, .st 1 1] else []

/-- Further arrivals after the first, each naming its count, waiting, then reading `x`
(`out 2`). -/
def moreCode (more : List (Option Nat)) : List WIns :=
  more.flatMap fun nd => [.arrive 0 { need := nd }, .out 2]

/-- `T2`: with `fl`, wait for the flag and read it relaxed (`out 4`); arrive naming `nd`, wait,
read `x` (`out 2`). -/
def t2Code (nd : Option Nat) (fl : Bool) (more : List (Option Nat) := []) : List WIns :=
  (if fl then [.waitNz 1, .out 4] else []) ++ [.arrive 0 { need := nd }, .out 2] ++ moreCode more

/-- `T1`, the main thread: a barrier expecting three members, spawn `T0` and `T2`, arrive naming
`n1` (by default `2`), wait, read `x` (`out 2`). By default nothing else; `T1` and `T2` then make
the arrivals `more` (each followed by a read), and `T0` arrives without waiting first when `arr`. -/
def code (kd : Option DropKind) (nd : Option Nat) (fl : Bool) (n1 : Option Nat := some 2)
    (more : List (Option Nat) := []) (arr : Bool := false) : List WIns :=
  [.bnew 0 3, .spawn 1 (t0Code kd fl arr), .spawn 2 (t2Code nd fl more), .arrive 0 { need := n1 },
    .out 2] ++ moreCode more

/-- The log of the run under the schedule `sch`. -/
def logOf (sch : List Nat) (kd : Option DropKind) (nd : Option Nat) (fl : Bool)
    (n1 : Option Nat := some 2) (more : List (Option Nat) := []) (arr : Bool := false) :
    Option (List (Ev Nat Unit)) :=
  match run wprog (orc sch) (wstart (code kd nd fl n1 more arr)) with
  | .ret l _ => some l
  | .div _ => none

/-- The barrier, `T0`, `T2` (codes `1`, `2`, `4`; the main thread's is `0`). -/
def bar : Tid := Tid.root.child 0
def t0 : Tid := Tid.root.child 1
def t2 : Tid := Tid.root.child 2

#guard [Tid.root.enc, bar.enc, t0.enc, t2.enc] == [0, 1, 2, 4]

/-! ## Runs -/

/-- The leaves of a log, as (phase, which drops the leave follows), a true test as a leave of its
phase. -/
def leavesOf (l : List (Ev Nat Unit)) : List (Nat × Option Nat) :=
  l.filterMap fun e => match e.2 with
    | .leave _ n d => some (n, d)
    | .test _ _ (some m) d => some (m, d)
    | _ => none

/-- The fault a log ends with, if any: its barrier fault's reason. -/
def faultOf (l : List (Ev Nat Unit)) : Option BarFail :=
  l.findSome? fun e => match e.2 with | .badBar _ why => some why | _ => none

/-- The phase the log's first drop is logged at, if any. -/
def dropAt (l : List (Ev Nat Unit)) : Option Nat :=
  l.findSome? fun e => match e.2 with | .drop _ n _ => some n | _ => none

/-- The end of the run under the schedule `sch`: its log, and its fault if it faulted. -/
def endOf (sch : List Nat) (kd : Option DropKind) (nd : Option Nat) (fl : Bool)
    (n1 : Option Nat := some 2) (more : List (Option Nat) := []) (arr : Bool := false) :
    Option (List (Ev Nat Unit) × Option (Fault TErr)) :=
  match run wprog (orc sch) (wstart (code kd nd fl n1 more arr)) with
  | .ret l (r, _) => some (l, match r with | .error f => some f.2 | .ok _ => none)
  | .div _ => none

/-- Every interleaving within `fuel` moves: the log of each one that ended, and its fault if it
faulted; and the number of interleavings `fuel` moves cut. -/
def logs (fuel : Nat) (k : Cfg TM TM Nat WCtl Nat) (pre : List (Ev Nat Unit)) :
    Runs (List (Ev Nat Unit) × Option (Fault TErr)) :=
  match fuel, k.readyList with
  | _, [] => ⟨[(pre, none)], 0⟩
  | 0, _ => ⟨[], 1⟩
  | n + 1, rs => Runs.join <| rs.map fun i =>
    match move wprog (orc []) k i with
    | some (.ret l (.ok (), k')) => logs n k' (pre ++ l)
    | some (.ret l (.error f, _)) => ⟨[(pre ++ l, some f)], 0⟩
    | _ => ⟨[], 1⟩

/-- Every interleaving of the program, within 40 moves. -/
def allRuns (kd : Option DropKind) (nd : Option Nat) (fl : Bool) (n1 : Option Nat := some 2) :
    Runs (List (Ev Nat Unit) × Option (Fault TErr)) :=
  logs 40 (wstart (code kd nd fl n1)) []

/-- The interleavings within `fuel` moves that follow `path` at their first branching points: a
move made when one thread is ready is forced; at each move made when several are, the next entry
of `path` picks the ready thread (by its position in `Cfg.readyList`); once `path` is spent, every
interleaving. The runs of the paths `[j]`, for each position `j` at the first branching point, are
those of `logs`, split. -/
def logsAlong (fuel : Nat) (k : Cfg TM TM Nat WCtl Nat) (pre : List (Ev Nat Unit)) :
    List Nat → Runs (List (Ev Nat Unit) × Option (Fault TErr))
  | [] => logs fuel k pre
  | j :: path =>
    match fuel, k.readyList with
    | _, [] => ⟨[], 0⟩
    | 0, _ => ⟨[], 1⟩
    | n + 1, rs =>
      let (i?, rest) := if rs.length = 1 then (rs[0]?, j :: path) else (rs[j]?, path)
      match i? with
      | none => ⟨[], 0⟩
      | some i =>
        match move wprog (orc []) k i with
        | some (.ret l (.ok (), k')) => logsAlong n k' (pre ++ l) rest
        | some (.ret l (.error f, _)) => ⟨[(pre ++ l, some f)], 0⟩
        | _ => ⟨[], 1⟩

/-- The interleavings of the program within 40 moves that follow `path` at their first branching
points (`logsAlong`). -/
def allRunsAlong (path : List Nat) (kd : Option DropKind) (nd : Option Nat) (fl : Bool)
    (n1 : Option Nat := some 2) : Runs (List (Ev Nat Unit) × Option (Fault TErr)) :=
  logsAlong 40 (wstart (code kd nd fl n1)) [] path

/-- The runs' (phase of the drop, fault's reason, leaves with the drops they follow) triples,
without repeats, the number of runs and of cuts, and whether every fault is of kind `unsupported`
under the default kinds. -/
def summary (r : Runs (List (Ev Nat Unit) × Option (Fault TErr))) :
    List (Option Nat × Option BarFail × List (Nat × Option Nat)) × Nat × Nat × Bool :=
  ((r.ended.map fun (l, _) => (dropAt l, faultOf l, leavesOf l)).eraseDups, r.ended.length, r.cut,
    r.ended.all fun (_, f) => f.all (·.kind wprog.kind wprog.poolKinds == .unsupported))

/-- **A drop after the phase completed**: the schedule that runs `T2`'s arrival before `T0` drops, so
that phase `0` completes on the two arrivals and the drop is logged at phase `1`. -/
def dropAfter : List Nat := [0, 0, 0, 0, 2, 2]

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
