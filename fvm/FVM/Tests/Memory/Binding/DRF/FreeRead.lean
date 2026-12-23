import FVM.Libraries.Memory.Binding.DRF.FreeRead
import FVM.Tests.Memory.Binding.DRF.LockCheck
import FVM.Tests.Memory.Binding.DRF.Basic

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.FreeRead`: counters read freely

Thread `0` writes `0` to the counters `c` (location `3`) and `d` (location `4`), the ordered
locations (`ordCD`), and spawns threads `1` and `2`. Thread `1` signals `c` (a release update from
`0` to `1`), then reads `d` (relaxed); thread `2` signals `d`, then reads `c`: each read is a free
read, as a condition variable's wait reads its counter.

* **Both reads read `0`** (`sbf`, store buffering through the counters): RC11 accepts it
  (`sbf_rc11`), SC does not (`sbf_not_sc`).
* **The free reads are outside the order** (`sbf_not_ord`): thread `1`'s read of `d` and thread
  `2`'s update of `d` are not ordered by happens-before.
* **Revalued, the free reads give an SC execution** (`sbf_reval`, on `drf_sc_lock_free_nogate`):
  the fragment and the order hold with the counter reads as free reads, the graph is race-free,
  and each counter has its initialising write before the read in program order, so a revaluation
  of the two reads is SC-consistent, with the same events and the other labels unchanged.
* **Mixed-size free reads** (`sbfMix`, at `WMo`, C11's orders with a width,
  `FVM.Tests.Memory.Binding.DRF.Basic`): the same graph with each update at width `4` and each free
  read at width `2`. A free read and the other thread's update of its counter are atomic and apart,
  so the graph is outside the fragment (`sbfMix_not_lockSync`), and unordered, so they race apart
  (`sbfMix_racyA`). The general theorem (`drf_sc_lock_free_nogateA`) asks only that no reads-from
  edge be an apart race (`sbfMix_rfApartFree`: each read reads an initialising write, before it
  through the spawns): revalued, the free reads give an SC execution (`sbfMix_reval`). A free read's
  value is ignored, so its apart race changes nothing its thread does.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check racyA_of_check napB_iff)

namespace FVM.Tests.Memory.Binding.DRF.FreeRead

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF

/-- the counters `c = 3` and `d = 4` are the ordered locations -/
def ordCD (x : Nat) : Bool := x == 3 || x == 4

/-- each thread signals its counter, then reads the other's; both reads read `0` -/
def sbfThr : Thr :=
  [initW [3, 4] 2, [.upd .rel 3 0 1, .rd .rlx 4 0], [.upd .rel 4 0 1, .rd .rlx 3 0]]
/-- the updates and the reads read the initialising writes -/
def sbfRf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]
/-- each counter's initialising write before its update -/
def sbfCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]
/-- store buffering through the counters -/
abbrev sbf : FVM.Tests.Concurrency.Model.Gr := mkG sbfThr sbfRf sbfCo

/-- the free reads: the counter reads -/
def sbfFree : List Eid := [⟨1, 1⟩, ⟨2, 1⟩]

theorem sbf_wf : sbf.Wf := wfB_iff.mp (by decide +kernel)
theorem sbf_rc11 : rc11.cons .forbidden sbf :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem sbf_not_sc : ¬ sc.cons .forbidden sbf :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)
theorem sbf_free : sbf.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **The counter reads are outside the order**: unordered with the other thread's update. -/
theorem sbf_not_ord : ¬ sbf.OrdFree RC11.rs11 ordCD (· ∈ ([] : List Eid)) :=
  not_ordFree_of_check (by decide +kernel) (by decide +kernel)

/-- Each counter's initialising write comes before the other thread's read of it, through the
spawn. -/
theorem sbf_src : ∀ r, r ∈ sbfFree → ∃ w, sbf.isW w ∧ sbf.sameLoc r w ∧ sbf.po w r := by
  intro r hr
  simp only [sbfFree, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨⟨0, 1⟩, ⟨_, rfl, rfl⟩, ⟨4, rfl, rfl⟩, ?_⟩
    have h1 : sbf.sb ⟨0, 1⟩ ⟨0, 2⟩ := ⟨rfl, by decide, rfl⟩
    have h2 : sbf.spawnE ⟨0, 2⟩ ⟨1, 1⟩ := ⟨rfl, rfl⟩
    exact .tail (.single (Graph.poStep_iff_union.mpr (.inl h1))) (Graph.poStep_iff_union.mpr (.inr (.inl h2)))
  · refine ⟨⟨0, 0⟩, ⟨_, rfl, rfl⟩, ⟨3, rfl, rfl⟩, ?_⟩
    have h1 : sbf.sb ⟨0, 0⟩ ⟨0, 3⟩ := ⟨rfl, by decide, rfl⟩
    have h2 : sbf.spawnE ⟨0, 3⟩ ⟨2, 1⟩ := ⟨rfl, rfl⟩
    exact .tail (.single (Graph.poStep_iff_union.mpr (.inl h1))) (Graph.poStep_iff_union.mpr (.inr (.inl h2)))

/-- **Revalued, the free reads give an SC execution** of the graph's events. -/
theorem sbf_reval : ∃ G', sbf.RevalAt (· ∈ sbfFree) G' ∧ G'.Wf ∧ sc.cons .forbidden G' :=
  drf_sc_lock_free_nogate (ord := ordCD) rs11_lock sbf_wf sbf_rc11
    (lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel))
    (ordFree_of_check (by decide +kernel) (by decide +kernel)) sbf_free (.inr sbf_src)
    (fun _ a b _ h _ => not_cau_of_check (by decide +kernel) a b h) (fun _ v => v)

/-! ## Mixed-size free reads -/

/-- each thread updates its counter at width `4`, then reads the other's at width `2`; both reads
read `0` -/
def sbfMixThr : List (List WL) :=
  [[.wr ⟨.na, 4⟩ 3 0, .wr ⟨.na, 4⟩ 4 0, .spawn 1, .spawn 2],
    [.upd ⟨.rel, 4⟩ 3 0 1, .rd ⟨.rlx, 2⟩ 4 0], [.upd ⟨.rel, 4⟩ 4 0 1, .rd ⟨.rlx, 2⟩ 3 0]]
/-- store buffering through the counters, the reads at another width -/
abbrev sbfMix : Graph WMo Nat Nat Empty := mkG sbfMixThr sbfRf sbfCo

theorem sbfMix_wf : sbfMix.Wf := wfB_iff.mp (by decide +kernel)
theorem sbfMix_rc11 : (RC11.cat11 : Cat WMo Nat Nat Empty).cons .forbidden sbfMix :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem sbfMix_not_sc : ¬ (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden sbfMix :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)
theorem sbfMix_free : sbfMix.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem sbfMix_lock : sbfMix.LockModes ordCD (· ∈ sbfFree) :=
  lockModes_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem sbfMix_ord : sbfMix.OrdFree RC11.rs11 ordCD (· ∈ sbfFree) :=
  ordFree_of_check (by decide +kernel) (by decide +kernel)

/-- **Outside the fragment**: a free read and the other thread's update of its counter are atomic
and apart. -/
theorem sbfMix_not_lockSync : ¬ sbfMix.LockSync ordCD (· ∈ sbfFree) := fun h =>
  absurd h.nap (by
    rw [← napB_iff (G := sbfMix) (fun e he => (mem_events e).mpr he)]
    decide +kernel)

/-- **The free reads race apart** with the other thread's update of their counter. -/
theorem sbfMix_racyA : ¬ sbfMix.RaceFreeA RC11.rs11 :=
  racyA_of_check (by decide +kernel) (by decide +kernel)

/-- An initialising write is before an event of a spawned thread in program order, through the
spawn. -/
theorem sbfMix_po {k s : Nat} {e : Eid} (hk : k < s) (hs : sbfMix.lab ⟨0, s⟩ = some (.spawn e.tid))
    (hm : sbfMix.mem ⟨0, s⟩) (he : sbfMix.mem e) : sbfMix.po ⟨0, k⟩ e :=
  have h1 : sbfMix.sb ⟨0, k⟩ ⟨0, s⟩ := ⟨rfl, hk, hm⟩
  have h2 : sbfMix.spawnE ⟨0, s⟩ e := ⟨hs, he⟩
  .tail (.single (Graph.poStep_iff_union.mpr (.inl h1))) (Graph.poStep_iff_union.mpr (.inr (.inl h2)))

/-- **No reads-from edge is an apart race**: each read reads an initialising write, which happens
before it. -/
theorem sbfMix_rfApartFree : sbfMix.RfApartFree RC11.rs11 := by
  rintro w r hrf ⟨-, -, -, -, hwr, -⟩
  apply hwr
  have hm := FVM.Concurrency.Graph.mem_of_rfOf (l := sbfRf) hrf
  simp only [sbfRf, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  refine RC11.po_sub_hb _ _ _ ?_
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sbfMix_po (s := 2) (by decide) rfl rfl rfl
  · exact sbfMix_po (s := 2) (by decide) rfl rfl rfl
  · exact sbfMix_po (s := 3) (by decide) rfl rfl rfl
  · exact sbfMix_po (s := 3) (by decide) rfl rfl rfl

/-- Each counter's initialising write comes before the other thread's read of it. -/
theorem sbfMix_src : ∀ r, r ∈ sbfFree → ∃ w, sbfMix.isW w ∧ sbfMix.sameLoc r w ∧ sbfMix.po w r := by
  intro r hr
  simp only [sbfFree, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨0, 1⟩, ⟨_, rfl, rfl⟩, ⟨4, rfl, rfl⟩, sbfMix_po (s := 2) (by decide) rfl rfl rfl⟩
  · exact ⟨⟨0, 0⟩, ⟨_, rfl, rfl⟩, ⟨3, rfl, rfl⟩, sbfMix_po (s := 3) (by decide) rfl rfl rfl⟩

/-- **Revalued, the mixed-size free reads give an SC execution**, by the general theorem. -/
theorem sbfMix_reval :
    ∃ G', sbfMix.RevalAt (· ∈ sbfFree) G' ∧ G'.Wf ∧
      (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden G' :=
  drf_sc_lock_free_nogateA rs11_lock sbfMix_wf sbfMix_rc11 sbfMix_lock sbfMix_ord sbfMix_free
    sbfMix_rfApartFree (.inr sbfMix_src)
    (fun _ a b _ h _ => not_cau_of_check (by decide +kernel) a b h) (fun _ v => v)

end FVM.Tests.Memory.Binding.DRF.FreeRead
