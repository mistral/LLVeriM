import FVM.Libraries.Memory.Binding.DRF.Lock
import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Deciding the fragment of locks and the order of ordered locations, for the lock tests

A test-support module next to `FVM.Tests.Memory.Binding.DRF.Check`. `lockSyncB` decides the fragment
of `FVM.Libraries.Memory.Binding.DRF.Lock` (`lockSync_of_check`), `lockModesB` its general fragment
(`lockModes_of_check`), `ordFreeB` the order of its ordered locations, from the rows of RC11's
happens-before (`ordFreeB_iff`, `ordFree_of_check`, `not_ordFree_of_check`). Each runs on one graph
from lists. `initW` is an initialising thread with plain writes; `ordM` makes the lock word `m = 3`
the only ordered location.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (napB napB_iff)

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-! ## Checkers -/

section Checks
variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O}

/-- the event accesses a location of `ord`, decided -/
def ordAccB (G : Graph Md X V O) (ord : X → Bool) (e : Eid) : Bool := (G.loc? e).any ord

omit [ModeClass Md] in
theorem ordAccB_iff {ord : X → Bool} {e : Eid} : ordAccB G ord e = true ↔ G.OrdAcc ord e := by
  unfold ordAccB OrdAcc; cases G.loc? e <;> simp

/-- **The fragment of locks, decided** on the events `evs`, gate reads `gs`. -/
def lockSyncB [DecidableEq X] (G : Graph Md X V O) (evs : List Eid) (ord : X → Bool)
    (gs : List Eid) : Bool :=
  evs.all (fun e => match G.lab e with
    | some l => !l.md ModeClass.syncs || l.md ModeClass.sc || ordAccB G ord e
    | none => true) &&
  gs.all (fun e => isRB G e && !isWB G e && ordAccB G ord e) && napB G evs

theorem lockSync_of_check [DecidableEq X] {evs : List Eid} {ord : X → Bool} {gs : List Eid}
    (hevs : ∀ e, G.mem e → e ∈ evs) (h : lockSyncB G evs ord gs = true) :
    G.LockSync ord (· ∈ gs) := by
  simp only [lockSyncB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun e l hl hs => ?_, fun e he => ?_⟩, (napB_iff hevs).mp h3⟩
  · have := h1 e (hevs e (mem_of_lab hl))
    simp only [hl, hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, ordAccB_iff] at this
    exact this
  · have := h2 e he
    simp only [Bool.not_eq_true'] at this
    obtain ⟨⟨hr, hw⟩, ho⟩ := this
    exact ⟨isRB_iff.mp hr, fun hw' => (by rw [isWB_iff.mpr hw'] at hw; cases hw), ordAccB_iff.mp ho⟩

/-- **The general fragment of locks, decided** on the events `evs`, gate reads `gs`: `lockSyncB`
without the condition on apart atomics. -/
def lockModesB (G : Graph Md X V O) (evs : List Eid) (ord : X → Bool) (gs : List Eid) : Bool :=
  evs.all (fun e => match G.lab e with
    | some l => !l.md ModeClass.syncs || l.md ModeClass.sc || ordAccB G ord e
    | none => true) &&
  gs.all (fun e => isRB G e && !isWB G e && ordAccB G ord e)

theorem lockModes_of_check {evs : List Eid} {ord : X → Bool} {gs : List Eid}
    (hevs : ∀ e, G.mem e → e ∈ evs) (h : lockModesB G evs ord gs = true) :
    G.LockModes ord (· ∈ gs) := by
  simp only [lockModesB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e l hl hs => ?_, fun e he => ?_⟩
  · have := h1 e (hevs e (mem_of_lab hl))
    simp only [hl, hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, ordAccB_iff] at this
    exact this
  · have := h2 e he
    simp only [Bool.not_eq_true'] at this
    obtain ⟨⟨hr, hw⟩, ho⟩ := this
    exact ⟨isRB_iff.mp hr, fun hw' => (by rw [isWB_iff.mpr hw'] at hw; cases hw), ordAccB_iff.mp ho⟩

variable [DecidableEq X] (Gs : Graph Md X V O) (coB : Eid → Eid → Bool) (evs : List Eid)
  (ord : X → Bool) (gs : List Eid)

/-- the `i`-th and the `j`-th events are kept accesses to an ordered location, one a write -/
def ordPairB (G : Graph Md X V O) (i j : Nat) : Bool :=
  decide (evAt evs i ≠ evAt evs j) && sameLocB G (evAt evs i) (evAt evs j) &&
    (isWB G (evAt evs i) || isWB G (evAt evs j)) && ordAccB G ord (evAt evs i) &&
    !decide (evAt evs i ∈ gs) && !decide (evAt evs j ∈ gs)

/-- **The order of the ordered locations, decided**: every such pair is happens-before ordered,
read off the rows of `RC11.hb rs`. -/
def ordFreeB (G : Graph Md X V O) (rs : RE Md X V O) : Bool :=
  allBelow evs.length fun i => allBelow evs.length fun j =>
    !ordPairB evs ord gs G i j || bget (ev Gs G coB evs (RC11.hb rs)) i j ||
      bget (ev Gs G coB evs (RC11.hb rs)) j i

variable {Gs coB evs ord gs}

/-- **The order check is exact**, when the closures of happens-before check. -/
theorem ordFreeB_iff (hl : Gs.lab = G.lab) (hG : G.Wf)
    (hco : ∀ a b, coB a b = true ↔ G.co a b) (hevs : ∀ e, G.mem e → e ∈ evs) (rs : RE Md X V O)
    (hok : evOk Gs G coB evs (RC11.hb rs) = true) :
    ordFreeB Gs coB evs ord gs G rs = true ↔ G.OrdFree rs ord (· ∈ gs) := by
  have spec := ev_spec hl hG hco hevs (RC11.hb rs) hok
  unfold ordFreeB
  rw [allBelow_iff]
  constructor
  · intro h a b hne hloc hw ho ka kb
    obtain ⟨i, hi, rfl⟩ := exists_evAt (hevs _ (mem_of_loc? ho.choose_spec.1))
    obtain ⟨j, hj, rfl⟩ := exists_evAt (hevs _ (mem_of_loc? (ho.of_sameLoc hloc).choose_spec.1))
    have := allBelow_iff.mp (h i hi) j hj
    have hp : ordPairB evs ord gs G i j = true := by
      have hw' : (isWB G (evAt evs i) || isWB G (evAt evs j)) = true := by
        rcases hw with h | h <;> simp [isWB_iff.mpr h]
      simp [ordPairB, hne, sameLocB_iff.mpr hloc, hw', ordAccB_iff.mpr ho, ka, kb]
    simp only [hp, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
    exact this.imp (spec i j hi hj).mp (spec j i hj hi).mp
  · intro h i hi
    refine allBelow_iff.mpr fun j hj => ?_
    cases hp : ordPairB evs ord gs G i j
    · rfl
    · simp only [ordPairB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.or_eq_true, isWB_iff, ordAccB_iff] at hp
      obtain ⟨⟨⟨⟨⟨hne, hloc⟩, hw⟩, ho⟩, ka⟩, kb⟩ := hp
      rcases h _ _ hne (sameLocB_iff.mp hloc) hw ho ka kb with h | h
      · simp [(spec i j hi hj).mpr h]
      · simp [(spec j i hj hi).mpr h]

/-- the order check of a graph from lists, with its closure check -/
abbrev ordChk (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid)) (ord : X → Bool)
    (gs : List Eid) (rs : RE Md X V O) : Bool × Bool :=
  (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events (RC11.hb rs),
    ordFreeB (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events ord gs (mkG thr rfL coL) rs)

theorem ordFree_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {rs : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : ordChk thr rfL coL ord gs rs = (true, true)) :
    (mkG thr rfL coL).OrdFree rs ord (· ∈ gs) := by
  simp only [ordChk, Prod.mk.injEq] at h
  exact (ordFreeB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) rs h.1).mp h.2

theorem not_ordFree_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {rs : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : ordChk thr rfL coL ord gs rs = (true, false)) :
    ¬ (mkG thr rfL coL).OrdFree rs ord (· ∈ gs) := fun hf => by
  simp only [ordChk, Prod.mk.injEq] at h
  have := (ordFreeB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) rs h.1).mpr hf
  rw [h.2] at this; cases this

end Checks

/-- the initialising thread: plain writes of `0` to the locations `xs`, then spawns of threads `1`
to `k` -/
def initW (xs : List Nat) (k : Nat) : List L :=
  xs.map (.wr .na · 0) ++ (List.range k).map (.spawn ·.succ)

/-- the lock word `m = 3` is the only ordered location -/
def ordM (x : Nat) : Bool := x == 3

end FVM.Tests.Memory.Binding.DRF
