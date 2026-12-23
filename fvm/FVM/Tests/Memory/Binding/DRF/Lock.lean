import FVM.Tests.Memory.Binding.DRF.LockCheck
import FVM.Tests.Memory.Binding.DRF.Basic

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Lock`: DRF-SC with locks on one graph

Thread `0` writes `0` to the test's locations with plain writes and spawns the test's threads
(`initW`). Location `3` is the lock word `m`, the only ordered location (`ordM`); `0` is plain data
`x`, `2` an SC flag `z`. Taking the lock is an acquire update of `m` from `0` to the thread's
number, releasing it a release update back to `0`. The fragment and the order are decided by
`FVM.Tests.Memory.Binding.DRF.LockCheck`'s checkers, consistency and races by
`FVM.Tests.Memory.Binding.DRF.Check`'s, each on one graph.

* **A mutex** (`mutex`): two threads each take `m`, write `x` (plain), release `m`. RC11-consistent,
  race-free, in the fragment, ordered, and not in the fragment of
  `FVM.Libraries.Memory.Binding.DRF.Graph`: `drf_sc_lock` makes it SC-consistent (`mutex_sc`). With
  a failed attempt (`mutexRetry`, a gate read) it is SC once the attempt is removed.
* **A stale failed attempt** (`retry`): thread `2` writes `z := 1` (SC), then fails to take `m`,
  reading thread `1`'s take, which thread `1` has released before reading `z = 0` (SC). In the
  fragment with the attempt as a gate read, so SC-consistent once it is removed (`retry_scOn`; the
  graph without it is checked directly); no coherence order makes the graph itself SC-consistent
  (`retry_not_sc`, by hand), so the removal is needed.

* **A mutex around mixed-size data** (`mutexMix`, the lock counterpart of `mpHb`): at `WMo` (C11's
  orders with a width, `FVM.Tests.Memory.Binding.DRF.Basic`), thread `1` writes `x := 1` (SC, width
  `4`) inside the lock, thread `2` then reads `x` (SC, width `2`) inside it. The two data accesses
  are atomic and apart, so the graph is outside the fragment (`mutexMix_not_lockSync`);
  happens-before orders them through the lock, so it has no race of either kind, and the general
  theorem (`drf_sc_lock_nogateA`) makes it SC-consistent (`mutexMix_sc`).

The graphs outside the fragment are in `FVM.Tests.Memory.Binding.DRF.LockOut`.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check raceFreeA_of_check napB_iff not_scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## A mutex -/

/-- two threads each take `m`, write `x` (plain), release `m`; thread `2` takes `m` after thread
`1` releases it -/
def mutexThr : Thr :=
  [initW [0, 3] 2, [.upd .acq 3 0 1, .wr .na 0 1, .upd .rel 3 1 0],
    [.upd .acq 3 0 2, .wr .na 0 2, .upd .rel 3 2 0]]
/-- each take reads the release before it, each release its own take -/
def mutexRf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 2⟩, ⟨1, 0⟩), (⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 2⟩, ⟨2, 0⟩)]
/-- coherence: `x` in thread order, `m` along the takes and releases -/
def mutexCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 0⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨2, 1⟩),
    (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 2⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨2, 2⟩),
    (⟨1, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 2⟩),
    (⟨1, 2⟩, ⟨2, 0⟩), (⟨1, 2⟩, ⟨2, 2⟩), (⟨2, 0⟩, ⟨2, 2⟩)]
/-- the mutex graph -/
abbrev mutex : FVM.Tests.Concurrency.Model.Gr := mkG mutexThr mutexRf mutexCo

theorem mutex_wf : mutex.Wf := wfB_iff.mp (by decide +kernel)
theorem mutex_rc11 : rc11.cons .forbidden mutex :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem mutex_free : mutex.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem mutex_lock : mutex.LockSync ordM (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem mutex_ord : mutex.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  ordFree_of_check (by decide +kernel) (by decide +kernel)
/-- the takes acquire and the releases release without being SC: outside
`FVM.Libraries.Memory.Binding.DRF.Graph`'s fragment -/
theorem mutex_not_scSync : ¬ mutex.ScSync := not_scSync_of_check (by decide +kernel)

/-- **DRF-SC with locks on the mutex**: SC-consistent. -/
theorem mutex_sc : sc.cons .forbidden mutex :=
  drf_sc_lock_nogate rs11_lock mutex_wf mutex_rc11 mutex_lock mutex_ord mutex_free fun _ h => by
    cases h

/-- the mutex where thread `2` first fails to take `m`: it reads thread `1`'s take, a gate read,
and tries again -/
def mutexRetryThr : Thr :=
  [initW [0, 3] 2, [.upd .acq 3 0 1, .wr .na 0 1, .upd .rel 3 1 0],
    [.rd .acq 3 1, .upd .acq 3 0 2, .wr .na 0 2, .upd .rel 3 2 0]]
/-- the failed attempt reads thread `1`'s take -/
def mutexRetryRf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 2⟩, ⟨1, 0⟩), (⟨2, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 2⟩), (⟨2, 3⟩, ⟨2, 1⟩)]
/-- `mutexRetry`'s coherence -/
def mutexRetryCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 0⟩, ⟨2, 2⟩), (⟨1, 1⟩, ⟨2, 2⟩),
    (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 2⟩), (⟨0, 1⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨2, 3⟩),
    (⟨1, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 0⟩, ⟨2, 3⟩),
    (⟨1, 2⟩, ⟨2, 1⟩), (⟨1, 2⟩, ⟨2, 3⟩), (⟨2, 1⟩, ⟨2, 3⟩)]
/-- the mutex graph with a failed attempt -/
abbrev mutexRetry : FVM.Tests.Concurrency.Model.Gr := mkG mutexRetryThr mutexRetryRf mutexRetryCo

/-- **DRF-SC with locks on the mutex with a failed attempt**: SC once the attempt is removed. -/
theorem mutexRetry_scOn : mutexRetry.ScOn .forbidden (fun e => ¬ e ∈ [(⟨2, 0⟩ : Eid)]) :=
  drf_sc_lock (ord := ordM) rs11_lock (wfB_iff.mp (by decide +kernel))
    (cons_of_check (by decide +kernel) (by decide +kernel))
    (lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel))
    (ordFree_of_check (by decide +kernel) (by decide +kernel))
    (raceFree_of_check (by decide +kernel) (by decide +kernel))

/-! ## A mutex around mixed-size data -/

/-- the lock word and the data initialised (plain, width `4`); thread `1` takes `m`, writes
`x := 1` (SC, width `4`), releases `m`; thread `2` then takes `m`, reads `x = 1` (SC, width `2`),
releases `m` -/
def mutexMixThr : List (List WL) :=
  [[.wr ⟨.na, 4⟩ 0 0, .wr ⟨.na, 4⟩ 3 0, .spawn 1, .spawn 2],
    [.upd ⟨.acq, 4⟩ 3 0 1, .wr ⟨.sc, 4⟩ 0 1, .upd ⟨.rel, 4⟩ 3 1 0],
    [.upd ⟨.acq, 4⟩ 3 0 2, .rd ⟨.sc, 2⟩ 0 1, .upd ⟨.rel, 4⟩ 3 2 0]]
/-- each take reads the release before it, each release its own take, the data read the data
write -/
def mutexMixRf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 2⟩, ⟨1, 0⟩), (⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 1⟩, ⟨1, 1⟩), (⟨2, 2⟩, ⟨2, 0⟩)]
/-- coherence: `x` and `m` in the order of the lock -/
def mutexMixCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 1⟩),
    (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 2⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨2, 2⟩),
    (⟨1, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 2⟩),
    (⟨1, 2⟩, ⟨2, 0⟩), (⟨1, 2⟩, ⟨2, 2⟩), (⟨2, 0⟩, ⟨2, 2⟩)]
/-- the mutex graph around mixed-size data -/
abbrev mutexMix : Graph WMo Nat Nat Empty := mkG mutexMixThr mutexMixRf mutexMixCo

theorem mutexMix_wf : mutexMix.Wf := wfB_iff.mp (by decide +kernel)
theorem mutexMix_rc11 : (RC11.cat11 : Cat WMo Nat Nat Empty).cons .forbidden mutexMix :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem mutexMix_lock : mutexMix.LockModes ordM (· ∈ ([] : List Eid)) :=
  lockModes_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem mutexMix_ord : mutexMix.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  ordFree_of_check (by decide +kernel) (by decide +kernel)

/-- Outside the fragment: the data accesses are atomic and apart. -/
theorem mutexMix_not_lockSync : ¬ mutexMix.LockSync ordM (· ∈ ([] : List Eid)) := fun h =>
  absurd h.nap (by
    rw [← napB_iff (G := mutexMix) (fun e he => (mem_events e).mpr he)]
    decide +kernel)

/-- **No race of either kind**: the lock orders the apart data accesses. -/
theorem mutexMix_freeA : mutexMix.RaceFreeA RC11.rs11 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **DRF-SC with locks in the general fragment on the mutex around mixed-size data**:
SC-consistent. -/
theorem mutexMix_sc : (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden mutexMix :=
  drf_sc_lock_nogateA rs11_lock mutexMix_wf mutexMix_rc11 mutexMix_lock mutexMix_ord
    mutexMix_freeA.raceFree mutexMix_freeA.rfApartFree fun _ h => by cases h

/-- The checker agrees. -/
example : (SC.cat : Cat WMo Nat Nat Empty).cons .forbidden mutexMix :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## A stale failed attempt: removing gate reads is needed -/

/-- thread `1` takes `m`, releases it, reads `z = 0` (SC); thread `2` writes `z := 1` (SC), then
fails to take `m`, reading thread `1`'s take, which thread `1` has released already (a stale value);
thread `2` is then blocked, waiting to try again -/
def retryThr : Thr :=
  [initW [2, 3] 2, [.upd .acq 3 0 1, .upd .rel 3 1 0, .rd .sc 2 0], [.wr .sc 2 1, .rd .acq 3 1]]
/-- the failed attempt reads the take -/
def retryRf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 2⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 0⟩)]
/-- `retry`'s coherence -/
def retryCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩)]
/-- the graph with a stale failed attempt -/
abbrev retry : FVM.Tests.Concurrency.Model.Gr := mkG retryThr retryRf retryCo

theorem retry_rc11 : rc11.cons .forbidden retry :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem retry_free : retry.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- **The graph is SC once the failed attempt is removed.** -/
theorem retry_scOn : retry.ScOn .forbidden (fun e => ¬ e ∈ [(⟨2, 1⟩ : Eid)]) :=
  drf_sc_lock (ord := ordM) rs11_lock (wfB_iff.mp (by decide +kernel)) retry_rc11
    (lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel))
    (ordFree_of_check (by decide +kernel) (by decide +kernel)) retry_free

/-- **No coherence order makes the graph SC-consistent** (its reads-from is the only one its values
allow: each value read has one writer). Coherence orders the take before the release, or the
release reads from a write after it; it orders the initial `z` before `z := 1`, or program order
through the spawn of thread `2` closes a cycle. Then the failed attempt comes before the release
(it reads the take), the release before thread `1`'s read of `z = 0`, that read before `z := 1`,
and `z := 1` before the failed attempt. -/
theorem retry_not_sc (c : Rel) (hW : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).Wf) :
    ¬ sc.cons .forbidden ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr) := by
  intro hsc
  have hac := SC.acyclic_of_cons hsc
  have total : ∀ a b x, ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).loc? a = some x →
      ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).loc? b = some x →
      ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).isW a → ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).isW b →
      a ≠ b → c a b ∨ c b a := fun a b x ha hb hwa hwb hne =>
    hW.co_total a b hwa hwb ⟨x, ha, hb⟩ hne
  have w10 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).isW ⟨1, 0⟩ := ⟨_, rfl, rfl⟩
  have w11 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).isW ⟨1, 1⟩ := ⟨_, rfl, rfl⟩
  have w00 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).isW ⟨0, 0⟩ := ⟨_, rfl, rfl⟩
  have w20 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).isW ⟨2, 0⟩ := ⟨_, rfl, rfl⟩
  have rf11 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).rf ⟨1, 1⟩ = some ⟨1, 0⟩ := rfl
  have rf12 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).rf ⟨1, 2⟩ = some ⟨0, 0⟩ := rfl
  have rf21 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).rf ⟨2, 1⟩ = some ⟨1, 0⟩ := rfl
  have sb1 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨1, 1⟩ ⟨1, 2⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have sb2 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨2, 0⟩ ⟨2, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩))
  have s03 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 0⟩ ⟨0, 3⟩ := Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, rfl⟩)
  have s32 : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).poStep ⟨0, 3⟩ ⟨2, 0⟩ := Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have sp : ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr).po ⟨0, 0⟩ ⟨2, 0⟩ := .tail (.single s03) s32
  rcases total ⟨1, 0⟩ ⟨1, 1⟩ 3 rfl rfl w10 w11 (by decide) with hm | hm
  · rcases total ⟨0, 0⟩ ⟨2, 0⟩ 2 rfl rfl w00 w20 (by decide) with hz | hz
    · -- the cycle through the failed attempt
      have e1 := SC.frAll_sub_ord _ _ (.inl ⟨by decide, _, rf21, hm⟩ :
        (RE.frAll : RE Mo Nat Nat Empty).den ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr) ⟨2, 1⟩ ⟨1, 1⟩)
      have e2 := SC.po_sub_ord _ _ sb1
      have e3 := SC.frAll_sub_ord _ _ (.inl ⟨by decide, _, rf12, hz⟩ :
        (RE.frAll : RE Mo Nat Nat Empty).den ({ retry with co := c } : FVM.Tests.Concurrency.Model.Gr) ⟨1, 2⟩ ⟨2, 0⟩)
      have e4 := SC.po_sub_ord _ _ sb2
      exact hac _ (.tail (.tail (.tail (.single e1) e2) e3) e4)
    · exact hac _ (.tail (.single (SC.po_sub_ord _ _ sp)) (.inr (.inr (.inl hz))))
  · exact hac _ (.tail (.single (.inr (.inl rf11))) (.inr (.inr (.inl hm))))

/-- thread `2` without its failed attempt -/
def retryErasedThr : Thr :=
  [initW [2, 3] 2, [.upd .acq 3 0 1, .upd .rel 3 1 0, .rd .sc 2 0], [.wr .sc 2 1]]
/-- the graph is SC-consistent without the failed attempt -/
example : sc.cons .forbidden (mkG retryErasedThr (retryRf.take 3) retryCo : FVM.Tests.Concurrency.Model.Gr) :=
  cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.DRF
