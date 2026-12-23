import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Tests of `DRF.Basic`: the fragments, race-freedom, K, apart modes and apart races

On message passing with plain data and an SC flag (`mp`): thread `1` writes `x := 1` (plain),
then `y := 1` (SC); thread `2` reads `y = 1` (SC), then `x = 1` (plain). The graph is well-formed,
RC11-consistent, in the fragment and race-free (by the checkers), so K applies: the data read reads
from a write that happens before it (`mp_rf_hb`), through the SC flag's synchronisation; and
happens-before into the plain data read ends with program order (`mp_hb_into`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check raceFreeA_of_check racyA_of_check scSync_of_check scModes_of_check not_scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-- message passing: plain data `x`, SC flag `y`, the reader sees both -/
def mpThr : Thr := [initNa 2, [.wr .na 0 1, .wr .sc 1 1], [.rd .sc 1 1, .rd .na 0 1]]
/-- `mp`'s reads-from: the flag read from the flag write, the data read from the data write -/
def mpRf : List (Eid × Eid) := [(⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨1, 0⟩)]
/-- `mp`'s coherence: each write after the initial one -/
def mpCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
/-- the message-passing graph -/
abbrev mp : FVM.Tests.Concurrency.Model.Gr := mkG mpThr mpRf mpCo

theorem mp_wf : mp.Wf := wfB_iff.mp (by decide +kernel)
theorem mp_rc11 : rc11.cons .forbidden mp := cons_of_check (by decide +kernel) (by decide +kernel)
theorem mp_sync : mp.ScSync := scSync_of_check (by decide +kernel)
theorem mp_free : mp.RaceFree RC11.rs11 := raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **K on message passing**: the plain data read's source happens before it. -/
theorem mp_rf_hb : (RC11.hb RC11.rs11).den mp ⟨1, 0⟩ ⟨2, 1⟩ :=
  rf_sub_hb rs11_ok mp_wf mp_rc11 mp_sync mp_free (by decide)

/-- Happens-before into the plain data read ends with program order. -/
theorem mp_hb_into : ∃ c, (c = ⟨1, 0⟩ ∨ (RC11.hb RC11.rs11).den mp ⟨1, 0⟩ c) ∧ mp.po c ⟨2, 1⟩ :=
  hb_into_plain mp_rf_hb (by unfold Graph.IsAtomic; decide) (by decide)

/-- The flag's synchronisation is a `po ∪ rf` path, as all of happens-before. -/
example : Rel.plus mp.porf ⟨1, 0⟩ ⟨2, 1⟩ := hb_porf rs11_ok.back mp_rf_hb

/-- The plain initial writes are outside nothing: plain modes do not synchronise. -/
example : ModeClass.syncs Mo.na = false := rfl
example : ModeClass.syncs Mo.rlx = true := rfl

/-! ## Synchronisation needs modes that are not apart

`WMo`: C11's orders with an access width, two widths that differ being apart (`ModeClass.apart`),
as two accesses of different extents are. Message passing with a release flag of width `4`: read
with acquire at width `4` it synchronises and the data accesses do not race (`mpSame_free`); read
at width `2` the reads-from edge is not synchronising (`RE.rfS`), so nothing orders the data
accesses and they race (`mpMixed_racy`), under either release sequence. Both graphs are
RC11-consistent. With SC accesses all through and atomic data, the mixed graph is race-free and
RC11-consistent but not SC-consistent (`mpMixedSc`): it is outside the fragment of the DRF-SC
theorem, whose `Graph.ScSync` asks that no two atomic accesses to one location be apart
(`mpMixedSc_not_sync`). -/

/-- C11's orders with an access width -/
structure WMo where
  /-- the order -/
  md : Mo
  /-- the width -/
  w : Nat
  deriving DecidableEq, Repr

/-- `WMo` classifies as its order; two widths that differ are apart. -/
instance : ModeClass WMo where
  atomic m := ModeClass.atomic m.md
  rel m := ModeClass.rel m.md
  acq m := ModeClass.acq m.md
  sc m := ModeClass.sc m.md
  apart m m' := m.w != m'.w

/-- labels at `WMo` -/
abbrev WL := Lab WMo Nat Nat Empty

/-- message passing: thread `0` writes the data `x := 1` (plain, width `1`) and the flag
`y := 1` (`ow`, width `4`); thread `1` reads the flag (`orr`, width `k`), then the data -/
def mpWid (ow orr : Mo) (k : Nat) : List (List WL) :=
  [[.wr ⟨.na, 1⟩ 0 1, .wr ⟨ow, 4⟩ 1 1], [.rd ⟨orr, k⟩ 1 1, .rd ⟨.na, 1⟩ 0 1]]

/-- each read reads the write of its location -/
def mpWidRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)]

/-- the same width: the flag synchronises -/
abbrev mpSame : Graph WMo Nat Nat Empty := mkG (mpWid .rel .acq 4) mpWidRf []
/-- another width: the flag does not synchronise -/
abbrev mpMixed : Graph WMo Nat Nat Empty := mkG (mpWid .rel .acq 2) mpWidRf []

theorem mpSame_rc11 : (RC11.cat11 : Cat WMo Nat Nat Empty).cons .forbidden mpSame :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem mpMixed_rc11 : (RC11.cat11 : Cat WMo Nat Nat Empty).cons .forbidden mpMixed :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Same width: no race.** -/
theorem mpSame_free : mpSame.RaceFree RC11.rs11 ∧ mpSame.RaceFree RC11.rs20 :=
  ⟨raceFree_of_check (by decide +kernel) (by decide +kernel),
    raceFree_of_check (by decide +kernel) (by decide +kernel)⟩

/-- **Another width: the data accesses race**, the flag's reads-from being no synchronisation. -/
theorem mpMixed_racy : ¬ mpMixed.RaceFree RC11.rs11 ∧ ¬ mpMixed.RaceFree RC11.rs20 :=
  ⟨racy_of_check (by decide +kernel) (by decide +kernel),
    racy_of_check (by decide +kernel) (by decide +kernel)⟩

/-- the mixed graph with SC flag accesses and SC data: thread `1` reads the flag `1` and the data
`0`, from an initialising SC write -/
def mpMixedScThr : List (List WL) :=
  [[.wr ⟨.sc, 1⟩ 0 0, .wr ⟨.sc, 4⟩ 1 0, .spawn 1, .spawn 2], [.wr ⟨.sc, 1⟩ 0 1, .wr ⟨.sc, 4⟩ 1 1],
    [.rd ⟨.sc, 2⟩ 1 1, .rd ⟨.sc, 1⟩ 0 0]]

/-- the SC version of the mixed graph -/
abbrev mpMixedSc : Graph WMo Nat Nat Empty :=
  mkG mpMixedScThr [(⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **Race-free and RC11-consistent, but not SC-consistent**: the flag's reads-from does not
synchronise, so RC11 allows the stale data read. -/
theorem mpMixedSc_rc11_not_sc :
    mpMixedSc.RaceFree RC11.rs11 ∧
      (RC11.cat11 : Cat WMo Nat Nat Empty).cons .forbidden mpMixedSc ∧
      ¬ (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden mpMixedSc :=
  ⟨raceFree_of_check (by decide +kernel) (by decide +kernel),
    cons_of_check (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel)⟩

/-- **So it is outside the fragment**: its atomic flag accesses are apart. -/
theorem mpMixedSc_not_sync : ¬ mpMixedSc.ScSync := not_scSync_of_check (by decide +kernel)

/-! ## Races of either kind: apart races count

The general DRF-SC theorem (`drf_scA`, `FVM.Libraries.Memory.Binding.DRF.Program`) drops
`NoApartAtomics` from the fragment (`Graph.ScModes`: every synchronising event is SC) and counts
apart races as races (`Graph.RaceA`, `Graph.RaceFreeA`). `mpMixedSc` is in that fragment and racy in
that sense: the flag write and the flag read of another width are apart, and happens-before orders
them neither way (`mpMixedSc_racyA`); so the theorem does not claim it SC. Its first race of either
kind has an SC witness (`exists_witnessA`): a program with it has an SC execution with a race of
either kind.

With the apart accesses ordered by happens-before (`mpHb`): the flag has one width, so it
synchronises; the data is written at width `4` and read at width `2`, both SC, apart but ordered
through the flag. The graph is outside the narrow fragment (`mpHb_not_sync`) and has no race of
either kind (`mpHb_freeA`), so K holds on its apart reads-from edge (`mpHb_rf_hb`) and the general
graph-level theorem makes it SC-consistent (`mpHb_sc`, `FVM.Tests.Memory.Binding.DRF.Graph`). -/

/-- `WMo`'s SC modes are SC orders, so they have the laws. -/
instance : ScLaws WMo where
  sc_atomic m h := ScLaws.sc_atomic m.md h
  sc_rel m h := ScLaws.sc_rel m.md h
  sc_acq m h := ScLaws.sc_acq m.md h

theorem mpMixedSc_wf : mpMixedSc.Wf := wfB_iff.mp (by decide +kernel)
theorem mpMixedSc_scModes : mpMixedSc.ScModes := scModes_of_check (by decide +kernel)

/-- **`mpMixedSc` has a race of either kind**, under either release sequence. -/
theorem mpMixedSc_racyA : ¬ mpMixedSc.RaceFreeA RC11.rs11 ∧ ¬ mpMixedSc.RaceFreeA RC11.rs20 :=
  ⟨racyA_of_check (by decide +kernel) (by decide +kernel),
    racyA_of_check (by decide +kernel) (by decide +kernel)⟩

/-- **Its first race of either kind has an SC witness.** -/
example : ∃ n, mpMixedSc.PorfClosed n ∧
    WitnessA RC11.rs11 .forbidden (mpMixedSc.restrict n).lab :=
  exists_witnessA rs11_ok mpMixedSc_wf mpMixedSc_rc11_not_sc.2.1 mpMixedSc_scModes
    mpMixedSc_racyA.1

/-- message passing with the flag at one width and the data at two: thread `1` writes the data
`x := 1` and the flag `y := 1` (SC, width `4`); thread `2` reads the flag (SC, width `4`), then the
data (SC, width `2`) -/
def mpHbThr : List (List WL) :=
  [[.wr ⟨.sc, 4⟩ 0 0, .wr ⟨.sc, 4⟩ 1 0, .spawn 1, .spawn 2], [.wr ⟨.sc, 4⟩ 0 1, .wr ⟨.sc, 4⟩ 1 1],
    [.rd ⟨.sc, 4⟩ 1 1, .rd ⟨.sc, 2⟩ 0 1]]

/-- the graph where thread `2` sees the flag and the data -/
abbrev mpHb : Graph WMo Nat Nat Empty :=
  mkG mpHbThr [(⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨1, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem mpHb_wf : mpHb.Wf := wfB_iff.mp (by decide +kernel)
theorem mpHb_rc11 : (RC11.cat11 : Cat WMo Nat Nat Empty).cons .forbidden mpHb :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem mpHb_scModes : mpHb.ScModes := scModes_of_check (by decide +kernel)

/-- Outside the narrow fragment: the data accesses are atomic and apart. -/
theorem mpHb_not_sync : ¬ mpHb.ScSync := not_scSync_of_check (by decide +kernel)

/-- **No race of either kind**: the apart data accesses are ordered through the flag. -/
theorem mpHb_freeA : mpHb.RaceFreeA RC11.rs11 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **K on an apart reads-from edge**: the data read's source happens before it. -/
theorem mpHb_rf_hb : (RC11.hb RC11.rs11).den mpHb ⟨1, 0⟩ ⟨2, 1⟩ :=
  rf_sub_hbA rs11_ok mpHb_wf mpHb_rc11 mpHb_scModes mpHb_freeA.raceFree mpHb_freeA.rfApartFree
    (by decide)

/-- **Graph-level DRF-SC with races of either kind**: the graph is SC-consistent. -/
theorem mpHb_sc : (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden mpHb :=
  sc_of_rc11_raceFreeA rs11_ok mpHb_wf mpHb_rc11 mpHb_scModes mpHb_freeA

/-- The checker agrees. -/
example : (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden mpHb :=
  cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.DRF
