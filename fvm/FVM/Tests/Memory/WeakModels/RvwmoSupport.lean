import FVM.Libraries.Memory.WeakModels.Rvwmo

/-!
# Test support for the tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`

The modes, threads and litmus shapes of the parts of `FVM.Tests.Memory.WeakModels.Rvwmo` and
`FVM.Tests.Memory.WeakModels.RvwmoLitmus`.

* **Modes**: `RvK`, an instruction set's access and fence kinds (plain, annotated, update, the two
  halves of a split read-modify-write, fences by predecessor and successor sets, a total-store-order
  fence), and `RvMd`, a kind with the dependencies and the pairing the event's mode cites, as a
  `ModeClass` instance. `annot` writes dependency and pairing lists, given as pairs of events, into
  the threads' modes.
* **Threads**: the initialising thread (`rinit`, `rinitN`) and the kinds the tests name (`frw`,
  `lr0`, `sc0`).
* **Litmus shapes** of `litmus-tests-riscv` (commit `08728ed`, BSD-2-Clause:
  `fvm/LICENSES/litmus-tests-riscv-BSD-2-Clause.txt`; `fvm/THIRD-PARTY.md`), each with its recorded
  herd and Flat verdict, which the parts `FVM.Tests.Memory.WeakModels.Rvwmo.Shapes0`–`2` decide and
  the other parts of `FVM.Tests.Memory.WeakModels.Rvwmo` reuse; `lrscD` pairs two split
  read-modify-writes, one per thread, as `FVM.Tests.Memory.WeakModels.RvwmoLitmus` does too.
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph

/-! ## Modes -/

/-- Access and fence kinds of an instruction set, opaque to the model. -/
inductive RvK where
  /-- an ordinary read or write -/
  | plain
  /-- a read or write with acquire (`aq`) and release (`rl`) bits, as herd7's model reads the
  litmus suite's `lw.aq` and `sw.rl`: release-consistent, not sequentially consistent -/
  | acc (aq rl : Bool)
  /-- a load-acquire or store-release of the specification's Zalasr extension, with its bits:
  always sequentially consistent (RCsc) -/
  | lasr (aq rl : Bool)
  /-- a read-modify-write that is one event, with its bits -/
  | amo (aq rl : Bool)
  /-- the read of a split read-modify-write (an exclusive read), with its bits -/
  | lr (aq rl : Bool)
  /-- the write of a split read-modify-write (an exclusive write), with its bits -/
  | sc (aq rl : Bool)
  /-- a fence ordering the predecessor set (`pr`: reads, `pw`: writes) before the successor set -/
  | fence (pr pw sr sw : Bool)
  /-- a total-store-order fence: every pair but a write then a read -/
  | tso
  deriving DecidableEq, Repr

/-- A kind with the dependencies and the pairing the event's mode cites. -/
structure RvMd where
  /-- the access or fence kind -/
  k : RvK
  /-- the dependencies: kind and position of an earlier event of the thread -/
  deps : List (DepKind × Nat) := []
  /-- the read a split read-modify-write's write is paired with -/
  pair? : Option Nat := none
  deriving DecidableEq, Repr

/-- The annotations of herd's `riscv-defs.cat`: `aq` acquires, `rl` releases, an annotated update or
exclusive access is sequentially consistent. (herd annotates a split read with only `rl` and a split
write with only `aq`; the specification does not. No test here uses them.) An annotated plain read
or write (`acc`) is not sequentially consistent, as herd reads the litmus suite's `lw.aq` and
`sw.rl`; a Zalasr load-acquire or store-release (`lasr`) is, as the specification says. Fences order
by their sets; the total-store-order fence all pairs but a write then a read. -/
instance : ModeClass RvMd where
  atomic _ := true
  acq m := match m.k with
    | .acc aq _ | .lasr aq _ | .amo aq _ | .lr aq _ | .sc aq _ => aq
    | _ => false
  rel m := match m.k with
    | .acc _ rl | .lasr _ rl | .amo _ rl | .lr _ rl | .sc _ rl => rl
    | _ => false
  sc m := match m.k with | .lasr aq rl | .amo aq rl | .lr aq rl | .sc aq rl => aq || rl | _ => false
  orders m k k' := match m.k, k, k' with
    | .fence pr pw sr sw, k, k' =>
      (match k with | .read => pr | .write => pw | _ => false) &&
        (match k' with | .read => sr | .write => sw | _ => false)
    | .tso, .write, .read => false
    | .tso, _, _ => true
    | _, _, _ => false
  excl m := match m.k with | .lr .. | .sc .. => true | _ => false
  deps m := m.deps
  pair? m := m.pair?

abbrev KL := Lab RvK Nat Nat Empty
abbrev KThr := List (List KL)
abbrev RL := Lab RvMd Nat Nat Empty
abbrev RThr := List (List RL)

/-- RVWMO at these labels -/
abbrev rv : Cat RvMd Nat Nat Empty := Rvwmo.cat

/-- **The threads with their dependencies and pairs**, each given as pairs (earlier event, later
event): the later event's mode cites the earlier one's position. -/
def annot (thr : KThr) (addr data ctrl rmw : List (Eid × Eid) := []) : RThr :=
  thr.mapIdx fun t l => l.mapIdx fun i lab =>
    let cites (ps : List (Eid × Eid)) : List Nat :=
      (ps.filter fun p => p.2 == (⟨t, i⟩ : Eid)).map (·.1.idx)
    lab.mapMd fun k => ⟨k, (cites addr).map (DepKind.addr, ·) ++ (cites data).map (.data, ·) ++
      (cites ctrl).map (.ctrl, ·), (cites rmw).head?⟩

#guard annot [[.rd .plain 0 0, .wr .plain 1 0]] (data := [(⟨0, 0⟩, ⟨0, 1⟩)]) ==
  ([[.rd ⟨.plain, [], none⟩ 0 0, .wr ⟨.plain, [(.data, 0)], none⟩ 1 0]] : RThr)
#guard (Lab.fence ⟨.tso, [], none⟩ : RL).md fun m => ModeClass.orders m .read .write
#guard !(Lab.fence ⟨.tso, [], none⟩ : RL).md fun m => ModeClass.orders m .write .read
#guard (Lab.wr ⟨.sc false true, [], some 0⟩ 0 1 : RL).md ModeClass.excl &&
  (Lab.wr ⟨.sc false true, [], some 0⟩ 0 1 : RL).md ModeClass.sc

/-- the initialising thread: plain writes of `0` to `x` (`0`) and `y` (`1`), spawns `1..k` -/
def rinit (k : Nat) : List KL :=
  [.wr .plain 0 0, .wr .plain 1 0] ++ (List.range k).map (.spawn ·.succ)

/-- the initialising thread for `n` locations and `k` threads -/
def rinitN (n k : Nat) : List KL :=
  (List.range n).map (fun l => .wr .plain l 0) ++ (List.range k).map (.spawn ·.succ)

/-- `fence rw,rw` -/
def frw : RvK := .fence true true true true
def lr0 : RvK := .lr false false
def sc0 : RvK := .sc false false

/-! ## Litmus shapes (locations `x` = 0, `y` = 1; thread `0` initialises)

Each with its recorded herd and Flat verdict (`Never`: forbidden, `Sometimes`: allowed), but
`amo2`, `lrsc2` and `mpRelAcq`, the modules' own variants, whose verdicts are derived by hand. -/

/-- `MP`: Sometimes -/
def mp : KThr := [rinit 2, [.wr .plain 0 1, .wr .plain 1 1], [.rd .plain 1 1, .rd .plain 0 0]]
/-- `MP+fence.rw.rws`: Never -/
def mpF : KThr := [rinit 2, [.wr .plain 0 1, .fence frw, .wr .plain 1 1],
  [.rd .plain 1 1, .fence frw, .rd .plain 0 0]]
/-- `SB`: Sometimes -/
def sb : KThr := [rinit 2, [.wr .plain 0 1, .rd .plain 1 0], [.wr .plain 1 1, .rd .plain 0 0]]
/-- `SB+fence.rw.rws`: Never -/
def sbF : KThr := [rinit 2, [.wr .plain 0 1, .fence frw, .rd .plain 1 0],
  [.wr .plain 1 1, .fence frw, .rd .plain 0 0]]
/-- `LB`: Sometimes; with data, control or address dependencies (`LB+datas`, `LB+ctrls`,
`LB+addrs`): Never -/
def lb : KThr := [rinit 2, [.rd .plain 0 1, .wr .plain 1 1], [.rd .plain 1 1, .wr .plain 0 1]]
def lbD : List (Eid × Eid) := [(⟨1, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨2, 1⟩)]
/-- `2+2W`: Sometimes; final `x = 1`, `y = 1` (each thread's first write coherence-last) -/
def w22 : KThr := [rinit 2, [.wr .plain 0 1, .wr .plain 1 2], [.wr .plain 1 1, .wr .plain 0 2]]
/-- `2+2W+fence.rw.rws`: Never -/
def w22F : KThr := [rinit 2, [.wr .plain 0 1, .fence frw, .wr .plain 1 2],
  [.wr .plain 1 1, .fence frw, .wr .plain 0 2]]
def w22co : List (Eid × Eid) := [(⟨2, 1⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)]
/-- `CoRR`: Never -/
def corr : KThr := [rinit 2, [.wr .plain 0 1], [.rd .plain 0 1, .rd .plain 0 0]]
/-- two updates adding `1` to `x`, both reading `0` (`LB+amoadds` reduced to one location): Never -/
def amo2 : KThr := [rinit 2, [.upd (.amo false false) 0 0 1], [.upd (.amo false false) 0 0 1]]
/-- two split increments, both succeeding from `0`: Never -/
def lrsc2 : KThr := [rinit 2, [.rd lr0 0 0, .wr sc0 0 1], [.rd lr0 0 0, .wr sc0 0 1]]
/-- each of threads `1` and `2` pairs its second event with its first -/
def lrscD : List (Eid × Eid) := [(⟨1, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨2, 1⟩)]
/-- `MP` whose flag is written by a releasing update and read by an acquiring split read: Never -/
def mpRelAcq : KThr := [rinit 2, [.wr .plain 0 1, .upd (.amo false true) 1 0 1],
  [.rd (.lr true false) 1 1, .rd .plain 0 0]]

end FVM.Tests.Memory.WeakModels.Rvwmo
