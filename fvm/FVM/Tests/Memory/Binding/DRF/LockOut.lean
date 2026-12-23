import FVM.Tests.Memory.Binding.DRF.LockCheck

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Lock`: where DRF-SC with locks stops

The threads of `FVM.Tests.Memory.Binding.DRF.Lock` (`initW`, the lock word `m = 3` the only ordered
location). Each graph below is RC11-consistent (or, for `scOrd`, would be), race-free and in the
fragment, checked on the one graph; that no coherence order makes it SC-consistent is proved by hand
(a cycle of `po ∪ com`), not by enumerating graphs.

* **The order is needed** (`peek`): an acquire read of `m` that sees it taken, kept (not a gate
  read), then reads `z = 0`. Not ordered (`peek_not_ord`), not SC. The witness of the broken order
  under SC is a closed prefix (`peekPre_witness`), not the execution with another coherence order.
* **Releasing another thread's lock** (`steal`) and **two concurrent release increments** of one
  word (`counterL`, the shape of a condition variable's sequence counter signalled by two threads
  outside the mutex): not ordered, not SC.
* **An SC access to an ordered location** (`scOrd`) is in the fragment: an SC update of `m` read by
  an acquire update, in a cycle with SC accesses elsewhere. Race-free and ordered, not SC, so the
  theorem predicts that RC11 rejects it (`scOrd_not_rc11`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## No coherence order makes these graphs SC -/

/-- the threads of `peek`, `steal` and `counterL`: thread `1` writes `z := 1` (SC), then accesses
`m` with `l1`; thread `2` accesses `m` with `l2`, then reads `z = 0` (SC) -/
def zmThr (l1 l2 : L) : Thr := [initW [2, 3] 2, [.wr .sc 2 1, l1], [l2, .rd .sc 2 0]]
/-- thread `1` reads the initial `m`, thread `2` reads thread `1`'s access and the initial `z` -/
def zmRf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]

/-- **No coherence order makes the shape SC-consistent**: coherence orders the initial `z` before
`z := 1` (or program order through the spawn of thread `1` closes a cycle), and then `z := 1`, the
access to `m`, thread `2`'s access reading it, its read of `z = 0` and `z := 1` again form a cycle
of `po ∪ com`, whatever the accesses to `m` are. -/
theorem zm_not_sc (l1 l2 : L) (coL : List (Eid × Eid)) (c : Rel)
    (hW : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).Wf) :
    ¬ sc.cons .forbidden ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr) := by
  intro hsc
  have hac := SC.acyclic_of_cons hsc
  have s02 : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 0⟩ ⟨0, 2⟩ :=
    (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have s21 : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 2⟩ ⟨1, 0⟩ :=
    (Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, rfl⟩)))
  have sb1 : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨1, 0⟩ ⟨1, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have sb2 : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨2, 0⟩ ⟨2, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have rf20 : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).rf ⟨2, 0⟩ = some ⟨1, 1⟩ :=
    rfl
  have rf21 : ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr).rf ⟨2, 1⟩ = some ⟨0, 0⟩ :=
    rfl
  rcases hW.co_total ⟨0, 0⟩ ⟨1, 0⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨2, rfl, rfl⟩ (by decide) with
    hz | hz
  · have e3 := SC.frAll_sub_ord _ _ (.inl ⟨by decide, _, rf21, hz⟩ :
      (RE.frAll : RE Mo Nat Nat Empty).den ({ mkG (zmThr l1 l2) zmRf coL with co := c } : FVM.Tests.Concurrency.Model.Gr)
        ⟨2, 1⟩ ⟨1, 0⟩)
    exact hac _ (.tail (.tail (.tail (.single (SC.po_sub_ord _ _ sb1)) (.inr (.inl rf20)))
      (SC.po_sub_ord _ _ sb2)) e3)
  · exact hac _ (.tail (.single (SC.po_sub_ord _ _ (.tail (.single s02) s21)))
      (.inr (.inr (.inl hz))))

/-! ## The order is needed -/

/-- thread `1` writes `z := 1` (SC), then takes `m`; thread `2` reads `m` with acquire, sees it
taken, and reads `z = 0` (SC) -/
abbrev peekThr : Thr := zmThr (.upd .acq 3 0 1) (.rd .acq 3 1)
/-- `peek`'s coherence -/
def peekCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
/-- the graph of a kept read of the lock word -/
abbrev peek : FVM.Tests.Concurrency.Model.Gr := mkG peekThr zmRf peekCo

theorem peek_rc11 : rc11.cons .forbidden peek :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem peek_free : peek.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem peek_lock : peek.LockSync ordM (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
/-- the take does not release, so the read of `m` is not ordered with it -/
theorem peek_not_ord : ¬ peek.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  not_ordFree_of_check (by decide +kernel) (by decide +kernel)
/-- no coherence order makes `peek` SC -/
theorem peek_not_sc (c : Rel) (hW : ({ peek with co := c } : FVM.Tests.Concurrency.Model.Gr).Wf) :
    ¬ sc.cons .forbidden ({ peek with co := c } : FVM.Tests.Concurrency.Model.Gr) :=
  zm_not_sc _ _ peekCo c hW

/-- `peek` without thread `2`'s read of `z`: a closed prefix -/
def peekPreThr : Thr := [initW [2, 3] 2, [.wr .sc 2 1, .upd .acq 3 0 1], [.rd .acq 3 1]]
/-- the prefix of `peek` -/
abbrev peekPre : FVM.Tests.Concurrency.Model.Gr := mkG peekPreThr (zmRf.take 2) peekCo

/-- **The witness of the broken order is a prefix**: SC-consistent and not ordered. No coherence
order makes `peek` SC (`peek_not_sc`), so the execution with another coherence order cannot
witness it. -/
theorem peekPre_witness : sc.cons .forbidden peekPre ∧
    ¬ peekPre.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  ⟨cons_of_check (by decide +kernel) (by decide +kernel),
    not_ordFree_of_check (by decide +kernel) (by decide +kernel)⟩

/-! ## Releasing another thread's lock, concurrent release increments -/

/-- `steal`'s and `counterL`'s coherence -/
def stealCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩)]
/-- thread `2` releases thread `1`'s lock: it exchanges `m` with `0`, reading the take -/
abbrev steal : FVM.Tests.Concurrency.Model.Gr := mkG (zmThr (.upd .acq 3 0 1) (.upd .rel 3 1 0)) zmRf stealCo

theorem steal_rc11 : rc11.cons .forbidden steal :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem steal_free : steal.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem steal_lock : steal.LockSync ordM (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem steal_not_ord : ¬ steal.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  not_ordFree_of_check (by decide +kernel) (by decide +kernel)
theorem steal_not_sc (c : Rel) (hW : ({ steal with co := c } : FVM.Tests.Concurrency.Model.Gr).Wf) :
    ¬ sc.cons .forbidden ({ steal with co := c } : FVM.Tests.Concurrency.Model.Gr) :=
  zm_not_sc _ _ stealCo c hW

/-- two release increments of one counter, the second reading the first -/
abbrev counterL : FVM.Tests.Concurrency.Model.Gr := mkG (zmThr (.upd .rel 3 0 1) (.upd .rel 3 1 2)) zmRf stealCo

theorem counterL_rc11 : rc11.cons .forbidden counterL :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem counterL_free : counterL.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem counterL_lock : counterL.LockSync ordM (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem counterL_not_ord : ¬ counterL.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  not_ordFree_of_check (by decide +kernel) (by decide +kernel)
theorem counterL_not_sc (c : Rel) (hW : ({ counterL with co := c } : FVM.Tests.Concurrency.Model.Gr).Wf) :
    ¬ sc.cons .forbidden ({ counterL with co := c } : FVM.Tests.Concurrency.Model.Gr) :=
  zm_not_sc _ _ stealCo c hW

/-! ## An SC access to an ordered location -/

/-- thread `1` writes `u := 1` (SC), then updates `m` from `0` to `1` (SC); thread `2` updates `m`
from `1` to `2` (acquire), then reads `y = 0` (SC); thread `3` writes `y := 1` (SC), then reads
`u = 0` (SC) -/
def scOrdThr : Thr :=
  [initW [1, 3, 4] 3, [.wr .sc 4 1, .upd .sc 3 0 1], [.upd .acq 3 1 2, .rd .sc 1 0],
    [.wr .sc 1 1, .rd .sc 4 0]]
/-- `scOrd`'s reads-from -/
def scOrdRf : List (Eid × Eid) :=
  [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩), (⟨3, 1⟩, ⟨0, 2⟩)]
/-- `scOrd`'s coherence -/
def scOrdCo : List (Eid × Eid) :=
  [(⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 1⟩, ⟨2, 0⟩), (⟨0, 0⟩, ⟨3, 0⟩)]
/-- the graph with an SC update of the lock word -/
abbrev scOrd : FVM.Tests.Concurrency.Model.Gr := mkG scOrdThr scOrdRf scOrdCo

theorem scOrd_wf : scOrd.Wf := wfB_iff.mp (by decide +kernel)
theorem scOrd_free : scOrd.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
/-- the SC update of `m` is in the fragment, as an access to an ordered location -/
theorem scOrd_lock : scOrd.LockSync ordM (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem scOrd_ord : scOrd.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  ordFree_of_check (by decide +kernel) (by decide +kernel)

/-- **No coherence order makes `scOrd` SC-consistent**: coherence orders the initial `y` and `u`
before `y := 1` and `u := 1` (or program order through the spawns closes a cycle), and then
`u := 1`, the SC update, the acquire update reading it, the read of `y = 0`, `y := 1`, the read of
`u = 0` and `u := 1` again form a cycle. -/
theorem scOrd_not_sc (c : Rel) (hW : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).Wf) :
    ¬ sc.cons .forbidden ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr) := by
  intro hsc
  have hac := SC.acyclic_of_cons hsc
  have s23 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 2⟩ ⟨0, 3⟩ := Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩)
  have s31 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 3⟩ ⟨1, 0⟩ := Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have s05 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 0⟩ ⟨0, 5⟩ := Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩)
  have s53 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 5⟩ ⟨3, 0⟩ := Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have sb1 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨1, 0⟩ ⟨1, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have sb2 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨2, 0⟩ ⟨2, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have sb3 : ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨3, 0⟩ ⟨3, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  rcases hW.co_total ⟨0, 0⟩ ⟨3, 0⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨1, rfl, rfl⟩ (by decide) with
    hy | hy
  · rcases hW.co_total ⟨0, 2⟩ ⟨1, 0⟩ ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨4, rfl, rfl⟩ (by decide) with
      hu | hu
    · have fy := SC.frAll_sub_ord _ _ (.inl ⟨by decide, _, rfl, hy⟩ :
        (RE.frAll : RE Mo Nat Nat Empty).den ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr) ⟨2, 1⟩ ⟨3, 0⟩)
      have fu := SC.frAll_sub_ord _ _ (.inl ⟨by decide, _, rfl, hu⟩ :
        (RE.frAll : RE Mo Nat Nat Empty).den ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr) ⟨3, 1⟩ ⟨1, 0⟩)
      have rfc : (SC.ord : RE Mo Nat Nat Empty).den ({ scOrd with co := c } : FVM.Tests.Concurrency.Model.Gr)
          ⟨1, 1⟩ ⟨2, 0⟩ := .inr (.inl rfl)
      exact hac _ (.tail (.tail (.tail (.tail (.tail (.single (SC.po_sub_ord _ _ sb1)) rfc)
        (SC.po_sub_ord _ _ sb2)) fy) (SC.po_sub_ord _ _ sb3)) fu)
    · exact hac _ (.tail (.single (SC.po_sub_ord _ _ (.tail (.single s23) s31)))
        (.inr (.inr (.inl hu))))
  · exact hac _ (.tail (.single (SC.po_sub_ord _ _ (.tail (.single s05) s53)))
      (.inr (.inr (.inl hy))))

/-- **RC11 rejects `scOrd`, as DRF-SC with locks predicts**: the graph is in the fragment, race-free
and ordered, so RC11-consistency would make it SC-consistent. RC11's `sb|≠loc ; hb ; sb|≠loc`
orders `u := 1` before the read of `y`, through the SC update and the acquire update. -/
theorem scOrd_not_rc11 : ¬ rc11.cons .forbidden scOrd := fun h =>
  scOrd_not_sc scOrd.co scOrd_wf
    (drf_sc_lock_nogate rs11_lock scOrd_wf h scOrd_lock scOrd_ord scOrd_free fun _ h => by cases h)

end FVM.Tests.Memory.Binding.DRF
