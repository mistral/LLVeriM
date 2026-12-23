import FVM.Tests.Memory.Binding.CohRC11.Basic

/-! Part of `FVM.Tests.Memory.Binding.CohRC11`: `GRmwSa`. -/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-! ## `GRmwSa`: every location accessed atomically, the plain stores made wider release stores

`GRmwS` with each plain store replaced by a two-byte release store covering the byte the other
thread's update accesses. Encoded with the byte modes of a byte-addressed language (`ByteMode`: the
access's mode, group, whole location and the byte's index; apart when the locations overlap without
being the same bytes, `AccLoc.mixed`), C++20's release sequence (`RC11.rs20`) and its per-access
reading (`JointRel.acc group idx last`). Cells: `x` is `0` (the wide store also writes `1`), `y` is
`10` (and `11`). Thread `0`: `s1: x := 5` release (i8), `u1: xchg x 1` acq_rel (i8), `p2: y := 4`
release (i16, bytes `10`, `11`); thread `1`: `s2: y := 6` release, `u2: xchg y 2` acq_rel,
`p1: x := 3` release (i16, bytes `0`, `1`); coherence `s1, p1, u1` at `0`, `s2, p2, u2` at `10`.
Every atomic write releases and every atomic read acquires (`Graph.RelAcq`).

**Claim**: the only revaluation coherence-only accepts is each update reading the wide
store (apart, so read in two parts), which closes `u1 po p2 rf u2 po p1 rf u1`; RC11 rejects it;
none, the release store (joint: atomicity) and itself are rejected; per event and per access. -/

/-- A byte mode of a byte-addressed language: mode, group, the whole access's `off` and `size` (one
block), the byte's index. -/
structure BM where
  md : Mo
  grp : Nat
  off : Nat
  size : Nat
  idx : Nat
  deriving DecidableEq, Repr

/-- Classified as its access; apart when the accesses overlap without being the same bytes. -/
instance : ModeClass BM where
  atomic m := ModeClass.atomic m.md
  rel m := ModeClass.rel m.md
  acq m := ModeClass.acq m.md
  sc m := ModeClass.sc m.md
  apart m m' := decide (m.off < m'.off + m'.size) && decide (m'.off < m.off + m.size) &&
    !(m.off == m'.off && m.size == m'.size)

/-- the access a byte belongs to (`ByteMode.group`) -/
def BM.group (m : BM) : Option Nat := some m.grp
/-- the byte's index (`ByteMode.idx`) -/
def BM.pos (m : BM) : Nat := m.idx
/-- the access's last byte (`ByteMode.last`) -/
def BM.last (m : BM) : Bool := m.idx + 1 == m.size

/-- Coherence-only and RC11 through updates read in two parts, per event, C++20's release
sequence. -/
abbrev cohB : Cat BM Nat Nat Empty := Coh.catJ BM.group BM.pos RC11.rs20
abbrev rcB : Cat BM Nat Nat Empty := RC11.catJ BM.group BM.pos RC11.rs20
/-- The same, per access (`JointRel.acc`'s reading). -/
abbrev cohBA : Cat BM Nat Nat Empty :=
  Coh.catJ BM.group BM.pos RC11.rs20 (JointRel.acc BM.group BM.pos BM.last)
abbrev rcBA : Cat BM Nat Nat Empty :=
  RC11.catJ BM.group BM.pos RC11.rs20 (JointRel.acc BM.group BM.pos BM.last)

/-- The narrow update and the wide store over its byte are apart; the narrow release store is
not. -/
example : ModeClass.apart (BM.mk .ar 1 0 1 0) (BM.mk .rel 5 0 2 0) = true := by decide
example : ModeClass.apart (BM.mk .ar 1 0 1 0) (BM.mk .rel 0 0 1 0) = false := by decide

/-- A source of a racing update of `GRmwSa`: none, its thread's release store, itself, the wide
store. -/
inductive SrcA where
  | none | rel | self | wide
  deriving DecidableEq, Repr

/-- `u1`'s source and value. -/
def saX : SrcA → Option Eid × Nat
  | .none => (none, 0) | .rel => (some ⟨0, 0⟩, 5) | .self => (some ⟨0, 1⟩, 1)
  | .wide => (some ⟨1, 2⟩, 3)

/-- `u2`'s source and value. -/
def saY : SrcA → Option Eid × Nat
  | .none => (none, 0) | .rel => (some ⟨1, 0⟩, 6) | .self => (some ⟨1, 1⟩, 2)
  | .wide => (some ⟨0, 2⟩, 4)

/-- `GRmwSa`'s threads. -/
def saThr (s1 s2 : SrcA) : List (List (Lab BM Nat Nat Empty)) :=
  [[.wr ⟨.rel, 0, 0, 1, 0⟩ 0 5, .upd ⟨.ar, 1, 0, 1, 0⟩ 0 (saX s1).2 1,
    .wr ⟨.rel, 2, 10, 2, 0⟩ 10 4, .wr ⟨.rel, 2, 10, 2, 1⟩ 11 0],
   [.wr ⟨.rel, 3, 10, 1, 0⟩ 10 6, .upd ⟨.ar, 4, 10, 1, 0⟩ 10 (saY s2).2 2,
    .wr ⟨.rel, 5, 0, 2, 0⟩ 0 3, .wr ⟨.rel, 5, 0, 2, 1⟩ 1 0]]

def saRf (s1 s2 : SrcA) : List (Eid × Eid) := optRf ⟨0, 1⟩ (saX s1).1 ++ optRf ⟨1, 1⟩ (saY s2).1

/-- coherence `s1, p1, u1` at `x`, `s2, p2, u2` at `y` -/
def saCo : List (Eid × Eid) := chain [⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 1⟩] ++ chain [⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 1⟩]

def srcsA : List SrcA := [.none, .rel, .self, .wide]

/-- **The cyclic revaluation: coherence-only accepts, RC11 rejects, per event and per access.** -/
example : cohB.cons .anyValue (mkG (saThr .wide .wide) (saRf .wide .wide) saCo) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : cohBA.cons .anyValue (mkG (saThr .wide .wide) (saRf .wide .wide) saCo) :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **RC11 rejects every revaluation**, per event and per access. -/
theorem sa_rcB (s1 s2 : SrcA) : ¬ rcB.cons .anyValue (mkG (saThr s1 s2) (saRf s1 s2) saCo) := by
  cases s1 <;> cases s2 <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sa_rcBA (s1 s2 : SrcA) : ¬ rcBA.cons .anyValue (mkG (saThr s1 s2) (saRf s1 s2) saCo) := by
  cases s1 <;> cases s2 <;>
    exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Coherence-only rejects every other revaluation**, per event and per access. -/
theorem sa_cohB (s1 s2 : SrcA) (h : (s1, s2) ≠ (.wide, .wide)) :
    ¬ cohB.cons .anyValue (mkG (saThr s1 s2) (saRf s1 s2) saCo) := by
  cases s1 <;> cases s2 <;> first
    | exact (h rfl).elim
    | exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sa_cohBA (s1 s2 : SrcA) (h : (s1, s2) ≠ (.wide, .wide)) :
    ¬ cohBA.cons .anyValue (mkG (saThr s1 s2) (saRf s1 s2) saCo) := by
  cases s1 <;> cases s2 <;> first
    | exact (h rfl).elim
    | exact not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
