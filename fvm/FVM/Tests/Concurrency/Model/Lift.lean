import FVM.Libraries.Concurrency.Model.Lift
import FVM.Libraries.Concurrency.Model.SC
import FVM.Tests.Concurrency.Model.Check

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Lift`

Cells stand for the halves of a word: a word access is two events, at cells `0` (low) and `1`
(high), a half access one event. A mode (`AM`) names the access's group, `0` for none, and the
cell's position in its access; `grp` reads the group. Thread `0` writes `0` to both cells with no
group, then spawns the others. Every write has its own value, so a read's value names its source.

* `RE.sameAccessB` on labels: one thread and one named group.
* **SC over whole accesses** (`scAcc`: SC's acyclic relation `SC.ord` lifted, `RE.liftAccess`).
  Per cell, SC accepts a word read that takes one half of a word write and the old other half
  (`ms1_lo_sc`, `ms1_hi_sc`), and a word read whose low half comes from one word write and whose
  high half comes from the other (`ms5_sc`); lifted, it rejects all three. It still accepts a word
  read whose halves come from two half writes (`ms2_scAcc`), and one that takes the half write's
  low half and the word write's high half, the half after the word in coherence (`ms3_scAcc`).
* The theorems applied: with no groups the lift is the relation (`den_liftAccess_of_none`); per-cell
  groups are finer than word groups, and reads-from between threads relates no two events of one
  access (`liftAccess_sub`); on `ms3`'s consistent graph, the read access sees the word write's low
  half, overwritten by the half write (`Graph.Wf.sees_of_liftAccess`); on `ms5`'s whole read, its
  two sources are one access (`Graph.Wf.untorn_of_liftAccess`).
-/

open FVM.Concurrency.Check (Allowed allowed_of_verdict not_allowed_of_verdict)

namespace FVM.Tests.Concurrency.Model.Lift

open FVM.Concurrency Graph RE FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-- a mode: the access's group (`0` for none) and the cell's position in its access -/
structure AM where
  /-- the access's group, `0` for none -/
  g : Nat
  /-- the position of the cell in its access -/
  c : Nat
  deriving DecidableEq, Repr

/-- Every access is atomic, with no annotation. -/
instance : ModeClass AM where
  atomic _ := true
  rel _ := false
  acq _ := false
  sc _ := false

/-- the access group of a mode -/
def grp (m : AM) : Option Nat := if m.g = 0 then none else some m.g

/-- one group per cell: finer than `grp` -/
def grpCell (m : AM) : Option (Nat × Nat) := if m.g = 0 then none else some (m.g, m.c)

abbrev L := Lab AM Nat Nat Empty
abbrev Thr := List (List L)

/-- a write of `v` to cell `x` by access `g`, at position `c` -/
def w (g x v : Nat) (c : Nat := x) : L := .wr ⟨g, c⟩ x v
/-- a read of `v` from cell `x` by access `g`, at position `c` -/
def r (g x v : Nat) (c : Nat := x) : L := .rd ⟨g, c⟩ x v
/-- thread `0`: both cells `0`, then spawn threads `1..k` -/
def init (k : Nat) : List L := [w 0 0 0, w 0 1 0] ++ (List.range k).map (.spawn ·.succ)

/-- **SC over whole accesses** -/
abbrev scAcc : Cat AM Nat Nat Empty where
  axs := [.acyclic (liftAccess grp SC.ord), .irrefl atomicity]
  hb := plus (liftAccess grp (union po rf))

abbrev sc : Cat AM Nat Nat Empty := SC.cat

/-! ## One access -/

#guard sameAccessB grp ⟨1, 0⟩ (w 1 0 1) ⟨1, 1⟩ (w 1 1 2)
#guard !sameAccessB grp ⟨1, 0⟩ (w 1 0 1) ⟨2, 0⟩ (r 1 0 1)
#guard !sameAccessB grp ⟨1, 0⟩ (w 1 0 1) ⟨1, 1⟩ (w 2 1 2)
#guard !sameAccessB grp ⟨0, 0⟩ (w 0 0 0) ⟨0, 1⟩ (w 0 1 0)
#guard !sameAccessB grp ⟨1, 0⟩ (w 1 0 1) ⟨1, 1⟩ (.spawn 2)

/-! ## SC per cell and over whole accesses -/

/-- MS1: one word write (`1` low, `2` high), one word read `(a, b)` -/
def ms1 (a b : Nat) : Thr := [init 2, [w 1 0 1, w 1 1 2], [r 2 0 a, r 2 1 b]]
/-- MS2: a half write to each half, one word read -/
def ms2 (a b : Nat) : Thr := [init 3, [w 1 0 1 0], [w 2 1 2 0], [r 3 0 a, r 3 1 b]]
/-- MS3: a word write of `3`, a half write of `1` to the low half, one word read -/
def ms3 (a b : Nat) : Thr := [init 3, [w 1 0 3, w 1 1 3], [w 2 0 1], [r 3 0 a, r 3 1 b]]
/-- MS5: two word writes (`1`, `2`), one word read -/
def ms5 (a b : Nat) : Thr :=
  [init 3, [w 1 0 1, w 1 1 1], [w 2 0 2, w 2 1 2], [r 3 0 a, r 3 1 b]]

theorem ms1_lo_sc : Allowed .forbidden sc (ms1 1 0) [] := allowed_of_verdict (by decide +kernel)
theorem ms1_hi_sc : Allowed .forbidden sc (ms1 0 2) [] := allowed_of_verdict (by decide +kernel)
theorem ms5_sc : Allowed .forbidden sc (ms5 2 1) [] := allowed_of_verdict (by decide +kernel)

theorem ms1_lo_scAcc : ¬ Allowed .forbidden scAcc (ms1 1 0) [] :=
  not_allowed_of_verdict (by decide +kernel)
theorem ms1_hi_scAcc : ¬ Allowed .forbidden scAcc (ms1 0 2) [] :=
  not_allowed_of_verdict (by decide +kernel)
theorem ms5_scAcc : ¬ Allowed .forbidden scAcc (ms5 2 1) [] :=
  not_allowed_of_verdict (by decide +kernel)
theorem ms1_new_scAcc : Allowed .forbidden scAcc (ms1 1 2) [] :=
  allowed_of_verdict (by decide +kernel)
theorem ms2_scAcc : Allowed .forbidden scAcc (ms2 1 2) [] :=
  allowed_of_verdict (by decide +kernel)
theorem ms3_scAcc : Allowed .forbidden scAcc (ms3 1 3) [(⟨1, 0⟩, ⟨2, 0⟩)] :=
  allowed_of_verdict (by decide +kernel)

/-! ## The theorems applied -/

/-- MS3's consistent graph: the read takes the half write's low half and the word write's high
half; the half write is coherence-after the word write. -/
abbrev ms3G : Graph AM Nat Nat Empty :=
  mkG (ms3 1 3) [(⟨3, 0⟩, ⟨2, 0⟩), (⟨3, 1⟩, ⟨1, 1⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem ms3G_wf : ms3G.Wf := wfB_iff.mp (by decide +kernel)
theorem ms3G_scAcc : scAcc.cons .forbidden ms3G :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- MS5's whole read: both halves from the second word write, coherence-after the first. -/
abbrev ms5G : Graph AM Nat Nat Empty :=
  mkG (ms5 2 2) [(⟨3, 0⟩, ⟨2, 0⟩), (⟨3, 1⟩, ⟨2, 1⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩),
      (⟨0, 1⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨2, 1⟩)]

theorem ms5G_wf : ms5G.Wf := wfB_iff.mp (by decide +kernel)
theorem ms5G_scAcc : scAcc.cons .forbidden ms5G :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- With no groups, the lift of SC's relation is SC's relation. -/
example : (liftAccess (fun _ : AM => (none : Option Nat)) SC.ord).den ms3G =
    (SC.ord : RE AM Nat Nat Empty).den ms3G :=
  den_liftAccess_of_none ms3G_wf (fun _ => rfl) _

theorem group_of_cell {l : L} {g c : Nat} (h : l.group grpCell = some (g, c)) :
    l.group grp = some g := by
  unfold Lab.group at h ⊢
  cases hm : l.mode? with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, Option.bind_some, grpCell, grp] at h ⊢
    split at h
    · cases h
    · simp_all

/-- Per-cell groups are finer than word groups, and reads-from between threads relates no two
events of one access: the per-cell lift of external reads-from is inside the per-word one. -/
example (G : Graph AM Nat Nat Empty) :
    Rel.Sub ((liftAccess grpCell rfe).den G) ((liftAccess grp rfe).den G) := by
  refine liftAccess_sub (fun a b h => ?_) (fun a b h hs => ?_)
  · obtain ⟨la, lb, ha, hb, ht, ⟨g, c⟩, h1, h2⟩ := den_sameAccess.mp h
    obtain ⟨c', h2'⟩ : ∃ c', lb.group grpCell = some (g, c') := ⟨c, h2⟩
    exact den_sameAccess.mpr ⟨la, lb, ha, hb, ht, g, group_of_cell h1, group_of_cell h2'⟩
  · obtain ⟨-, la, lb, -, -, hne⟩ := h
    exact of_decide_eq_true hne (tid_of_sameAccess hs)

/-- **Single-copy atomicity** on MS3: the read's high half reads the word write's (thread `1`), so
its low half sees the word write's low half, here through the half write coherence-after it. -/
example : ms3G.Sees ⟨3, 0⟩ ⟨1, 0⟩ :=
  ms3G_wf.sees_of_liftAccess (x := ⟨3, 0⟩) (y := ⟨3, 1⟩) (w' := ⟨1, 1⟩) (w := ⟨1, 0⟩)
    (ms3G_scAcc.2.2 _ (.head _)) (fun _ _ h => .inr (.inl h.1)) SC.frAll_sub_ord
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 3, rfl, rfl⟩))) rfl
    (by decide) (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 1, rfl, rfl⟩)))
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

/-- **No tearing between write accesses that cover the read**, on MS5's whole read: its two
sources are one access. -/
example : (opt (sameAccess grp) : RE AM Nat Nat Empty).den ms5G ⟨2, 0⟩ ⟨2, 1⟩ :=
  ms5G_wf.untorn_of_liftAccess (x := ⟨3, 0⟩) (y := ⟨3, 1⟩) (w₁' := ⟨2, 1⟩) (w₂' := ⟨2, 0⟩)
    (ms5G_scAcc.2.2 _ (.head _)) (fun _ _ h => .inr (.inl h.1)) SC.frAll_sub_ord
    (fun _ _ h => .inr (.inr (.inl h)))
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 3, rfl, rfl⟩))) rfl rfl
    (by decide) (by decide)
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 2, rfl, rfl⟩)))
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 2, rfl, rfl⟩)))
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨1, rfl, rfl⟩ ⟨0, rfl, rfl⟩

end FVM.Tests.Concurrency.Model.Lift
