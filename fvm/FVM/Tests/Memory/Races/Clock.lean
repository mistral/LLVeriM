import FVM.Libraries.Memory.Races.Clock
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Memory.Races.Clock`

The laws on small clocks over natural-number threads: an instance of each, checked on the clocks
too; a clock that names a thread twice, whose join exceeds the greater of the two counts, which is
why the join's laws are inequalities; and threads compared by a `==` that is not lawful, under
which setting a count does not set it, which is why the laws ask for `LawfulBEq`. Then the races
of three hand-made records over the tests' modes of graphs and models
(`FVM.Tests.Concurrency.Model.Support`): an instance of `hbPairs_filter`, dropping a fence; a
list out of position order, from which dropping the fence adds a race; and a record that races,
whose dropping loses one. Last, the accesses of a small run in position order (`hbAccs_pairwise`).
-/

open FVM.Memory.Races FVM.Concurrency
open FVM.Tests.Concurrency.Model (Mo)

namespace FVM.Tests.Memory.Races.Clock

/-- A clock: thread `0` at `2`, thread `1` at `5`. -/
def a : VClock Nat := [(0, 2), (1, 5)]

/-- Another: thread `0` at `4`, thread `2` at `1`. -/
def b : VClock Nat := [(0, 4), (2, 1)]

/-- Setting thread `0`'s count sets it. -/
example : (a.set 0 7).get 0 = 7 := by rw [VClock.get_set]; rfl

/-- Setting thread `0`'s count leaves thread `1`'s. -/
example : (a.set 0 7).get 1 = 5 := by rw [VClock.get_set]; rfl

#guard (a.set 0 7).get 0 == 7 && (a.set 0 7).get 1 == 5 && (a.set 0 7).get 2 == 0

/-- The join of `a` and `b` holds `a`. -/
example (u : Nat) : a.get u ≤ (a.join b).get u := VClock.le_get_join_left a b u

/-- The join of `a` and `b` holds `b`. -/
example (u : Nat) : b.get u ≤ (a.join b).get u := VClock.le_get_join_right a b u

-- Clocks that name each thread once: the join is the greater of the two counts.
#guard [0, 1, 2, 3].all fun u => (a.join b).get u == max (a.get u) (b.get u)

/-- A clock that names thread `0` twice: `VClock.get` reads the first entry, `2`. -/
def dup : VClock Nat := [(0, 2), (0, 9)]

-- The join takes the greater of every entry, so it exceeds both counts of thread `0`.
#guard dup.get 0 == 2 && a.get 0 == 2 && (a.join dup).get 0 == 9

/-- Threads compared by a `==` that is never true, so not lawful. -/
structure W where
  /-- the thread's number -/
  n : Nat

instance : BEq W := ⟨fun _ _ => false⟩

-- Setting a count then reads nothing back: `VClock.get_set` needs `LawfulBEq`.
#guard VClock.get (VClock.set ([] : VClock W) ⟨0⟩ 3) ⟨0⟩ == 0

/-! ## Records that race with nothing -/

/-- Two threads. -/
def u₁ : Tid := Tid.root.child 0
def u₂ : Tid := Tid.root.child 1

/-- One cell per location. -/
def cfg : HbCfg Nat := { ov := (· == ·), same := (· == ·) }

/-- `u₁` writes cell `0`, plainly, at position `0`. -/
def ra : HbRec Mo Nat Nat Empty := { pos := 0, tid := u₁, clock := [(u₁, 1)], lab := .wr .na 0 7 }

/-- `u₁` makes a fence at position `p`: it races with nothing. -/
def rx (p : Nat) : HbRec Mo Nat Nat Empty :=
  { pos := p, tid := u₁, clock := [(u₁, 2)], lab := .fence .sc }

/-- `u₂` reads cell `0`, plainly, at position `2`, having seen nothing of `u₁`. -/
def rb : HbRec Mo Nat Nat Empty := { pos := 2, tid := u₂, clock := [(u₂, 1)], lab := .rd .na 0 7 }

/-- The records that are accesses of a location. -/
def isAcc (r : HbRec Mo Nat Nat Empty) : Bool := r.lab.loc?.isSome

-- In position order, the write and the read race; the fence races with nothing.
#guard (hbPairs cfg [ra, rx 1, rb]).map (fun (a, b) => (a.pos, b.pos)) == [(0, 2)]

/-- Dropping the fence keeps the races. -/
example : hbPairs cfg ([ra, rx 1, rb].filter isAcc) = hbPairs cfg [ra, rx 1, rb] :=
  hbPairs_filter (by decide) (by decide)

-- Out of position order (the fence at position `9`, first), the race is not found; dropping the
-- fence finds it: the theorem needs the order.
#guard (hbPairs cfg [rx 9, ra, rb]).isEmpty &&
  (hbPairs cfg ([rx 9, ra, rb].filter isAcc)).length == 1

-- Dropping a record that races loses its race: the theorem needs the dropped ones to race with
-- nothing.
#guard (hbPairs cfg ([ra, rx 1, rb].filter (·.pos != 0))).isEmpty

/-! ## The pass's accesses in position order -/

/-- A small run: `main` spawns `u₁`, which writes cell `0`; `main` makes a fence; `u₁` reads the
cell. -/
def run : List (Ev Unit (Lab Mo Nat Nat Empty)) :=
  [(Tid.root, .spawn u₁), (u₁, .mem (.wr .na 0 7)), (Tid.root, .mem (.fence .sc)),
    (u₁, .mem (.rd .na 0 7))]

/-- Its accesses, oldest first, are at increasing positions. -/
example : (hbAccs cfg (fun _ _ => false) run).Pairwise (fun a b => a.pos < b.pos) :=
  hbAccs_pairwise cfg (fun _ _ => false) run

#guard (hbAccs cfg (fun _ _ => false) run).map (·.pos) == [0, 1, 2]

end FVM.Tests.Memory.Races.Clock
