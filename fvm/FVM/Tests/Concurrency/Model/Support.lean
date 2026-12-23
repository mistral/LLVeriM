import FVM.Tests.Concurrency.Model.Check

/-!
# Test support for the model tests: modes, and a graph with spawn, join and fences

* `Mo`: the memory orders of C11 litmus tests as a `ModeClass` instance; `L`, `Thr`: labels and
  threads over natural-number locations and values; `init k`: the initialising thread (docs: graphs
  and models, "The initial state"), which
  writes `0` to `x` (`0`) and `y` (`1`) with release writes and spawns threads `1` to `k`.
* `sc`: SC at these labels.
* `G0`: a graph that uses every feature of program order and of the models' synchronisation:
  thread `0` initialises `x`, spawns threads `1` and `2`, joins both, runs an SC fence and reads
  `x`; thread `1` runs a release fence and writes `x := 1` with release; thread `2` reads it with
  acquire and runs an acquire fence. Both reads read `x := 1`. Well-formed (`G0_wf`) and consistent
  under SC (`G0_sc`).
* `GAg`, `GDt`, `GNV`: graphs with causal edges, an agent's read of a write made after its
  unordered spawn, a read of a write made after a detach that follows the reader's spawn, and an
  agent that reads no write of its spawner; the first two fail the causal axiom, the third passes.
* `allowed`, `forbidden`: a litmus outcome allowed or forbidden, from the checker's verdict.
* `OM`: the memory orders with a level, low (`OM.low`) or high (`OM.high`), whose apartness is
  one-sided: a low mode is apart from a high one, not the other way round. It tells apart the two
  orders in which a rule may read apartness (docs: graphs and models, "Access modes"); `OL`, its
  labels.
-/

open FVM.Concurrency.Check (holds_of_check not_holds_of_check verdict Allowed allowed_of_verdict not_allowed_of_verdict)

namespace FVM.Tests.Concurrency.Model

open FVM.Concurrency Graph
open FVM.Concurrency.Check

/-- The memory orders of C11 litmus tests: non-atomic, relaxed, acquire, release, acquire-release,
sequentially consistent. -/
inductive Mo where
  | na | rlx | acq | rel | ar | sc
  deriving DecidableEq, Repr

instance : ModeClass Mo where
  atomic | .na => false | _ => true
  rel | .rel | .ar | .sc => true | _ => false
  acq | .acq | .ar | .sc => true | _ => false
  sc | .sc => true | _ => false

abbrev L := Lab Mo Nat Nat Empty
abbrev Thr := List (List L)
abbrev Gr := Graph Mo Nat Nat Empty

/-- The tests' memory orders with a level, low or high (`hi`), whose apartness is one-sided: a low
mode is apart from a high one, and a high mode from none. No language's modes are so: the type tells
apart the two orders in which a rule may pass two modes to `ModeClass.apart`. -/
structure OM where
  order : Mo
  hi : Bool
  deriving DecidableEq, Repr

instance : ModeClass OM where
  atomic m := ModeClass.atomic m.order
  rel m := ModeClass.rel m.order
  acq m := ModeClass.acq m.order
  sc m := ModeClass.sc m.order
  apart m m' := !m.hi && m'.hi

/-- the order `o` at the low level -/
abbrev OM.low (o : Mo) : OM := ⟨o, false⟩
/-- the order `o` at the high level -/
abbrev OM.high (o : Mo) : OM := ⟨o, true⟩

abbrev OL := Lab OM Nat Nat Empty

/-- the initialising thread: writes `0` to `x` and `y`, spawns threads `1` to `k` -/
def init (k : Nat) : List L := [.wr .rel 0 0, .wr .rel 1 0] ++ (List.range k).map (.spawn ·.succ)

abbrev sc : Cat Mo Nat Nat Empty := SC.cat

#guard (Lab.wr Mo.rel 0 0 : L).md ModeClass.rel
#guard !(Lab.rd Mo.rlx 0 0 : L).md ModeClass.acq
#guard (Lab.fence Mo.sc : L).md ModeClass.sc && (Lab.fence Mo.sc : L).isF
#guard !(Lab.spawn 1 : L).md ModeClass.atomic

/-! ## A graph with spawn, join and fences -/

def g0Thr : Thr :=
  [[.wr .rel 0 0, .spawn 1, .spawn 2, .join 1, .join 2, .fence .sc, .rd .acq 0 1],
   [.fence .rel, .wr .rel 0 1],
   [.rd .acq 0 1, .fence .acq]]

def g0Rf : List (Eid × Eid) := [(⟨0, 6⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩)]
def g0Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 1⟩)]

abbrev G0 : Gr := mkG g0Thr g0Rf g0Co

theorem G0_wf : G0.Wf := wfB_iff.mp (by decide +kernel)

theorem G0_sc : sc.cons .forbidden G0 := cons_of_check (by decide +kernel) (by decide +kernel)

/-- Thread `1`'s write, thread `0`'s `join 1` and its read of `x`. -/
theorem G0_po_join : G0.po ⟨1, 1⟩ ⟨0, 6⟩ :=
  Relation.TransGen.tail (b := ⟨0, 3⟩) (.single
      (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨by decide, by decide⟩)))))
    (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))

/-- Thread `0`'s initial write, its `spawn 2` and thread `2`'s read. -/
theorem G0_po_spawn : G0.po ⟨0, 0⟩ ⟨2, 0⟩ :=
  Relation.TransGen.tail (b := ⟨0, 2⟩) (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
    (Graph.poStep_iff_union.mpr (.inr (.inl ⟨by decide, by decide⟩)))

/-! ## Graphs with causal edges

Orders a run puts on events that carry no visibility (`Graph.cau`), on three small graphs. In
the first two a read takes a write that every run makes after it; the third reads no write.

* `GAg`, an asynchronous agent: thread `0` reads `x = 1`, then starts thread `1` with a spawn that
  orders nothing; thread `1` writes `x := 1`, the write the read takes. Every run puts the read
  before the spawn before the write.
* `GDt`, a detach: thread `0` reads `y = 1`, then spawns thread `2`; thread `1` detaches thread `2`,
  then writes `y := 1`, the write the read takes. The detach succeeds only once thread `2` exists,
  so every run puts the read before the write.
* `GNV`, no visibility: thread `0` writes `x := 1`, then starts thread `1` with a spawn that orders
  nothing; thread `1` reads `x = 0`, with no source write.
-/

def agThr : Thr := [[.rd .rlx 0 1, .spawn 1 .unsync], [.wr .rlx 0 1]]
abbrev GAg : Gr := mkG agThr [(⟨0, 0⟩, ⟨1, 0⟩)] []

def dtThr : Thr := [[.rd .rlx 1 1, .spawn 2], [.detach 2, .wr .rlx 1 1], []]
abbrev GDt : Gr := mkG dtThr [(⟨0, 0⟩, ⟨1, 1⟩)] []

def nvThr : Thr := [[.wr .rlx 0 1, .spawn 1 .unsync], [.rd .rlx 0 0]]
abbrev GNV : Gr := mkG nvThr [] []

theorem GAg_wf : GAg.Wf := wfB_iff.mp (by decide +kernel)
theorem GDt_wf : GDt.Wf := wfB_iff.mp (by decide +kernel)
theorem GNV_wf : GNV.Wf := wfB_iff.mp (by decide +kernel)

/-- The agent's graph fails the causal axiom: `rd x 1 →po spawn →cau wr x 1 →rf rd x 1`. -/
theorem GAg_not_causal : ¬ (Cat.causalAx : Ax Mo Nat Nat Empty).holds GAg :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

/-- So does the detach's: `rd y 1 →po spawn →cau detach →po wr y 1 →rf rd y 1`. -/
theorem GDt_not_causal : ¬ (Cat.causalAx : Ax Mo Nat Nat Empty).holds GDt :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

/-- The graph with no visibility passes it: its read takes no write. -/
theorem GNV_causal : (Cat.causalAx : Ax Mo Nat Nat Empty).holds GNV :=
  holds_of_check (by decide +kernel) (by decide +kernel)

/-! ## Verdicts from the checker -/

section Derived
variable {thr : Thr} {src : Sourceless} {coReq : List (Eid × Eid)}

/-- an allowed outcome, from the checker -/
theorem allowed {c : Cat Mo Nat Nat Empty} (h : verdict thr src c coReq = some true) :
    Allowed src c thr coReq := allowed_of_verdict h

/-- a forbidden outcome, from the checker -/
theorem forbidden {c : Cat Mo Nat Nat Empty} (h : verdict thr src c coReq = some false) :
    ¬ Allowed src c thr coReq := not_allowed_of_verdict h

end Derived

end FVM.Tests.Concurrency.Model
