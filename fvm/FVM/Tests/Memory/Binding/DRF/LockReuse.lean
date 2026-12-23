import FVM.Libraries.Memory.Binding.DRF.Rule
import FVM.Tests.Memory.Binding.DRF.LockProg
import FVM.Libraries.Memory.Binding.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.LockChain`'s locations written once: a reused block

**A block freed by one thread and reused by another** (`reuse`). Location `3` is the freed block's
end byte, the only ordered location (`ordM`); `0` is the address the two blocks share; `4` is the
reusing block's end byte. No initialising thread: a read with no source is allowed
(`Sourceless.anyValue`), and under the race rule the memory starts at `0`
(`InitConv.init fun _ => 0`), `0` for an end byte meaning the block is live.
* thread `0` checks the block is live (a plain read of its end byte), writes the address, and
  frees the block: a releasing write of `1` (gone) to the end byte;
* thread `1` allocates over the block, reading its end byte gone with an acquiring read, checks
  its own block is live (a plain read of `4`), and writes the address.

The allocation's read synchronises with the free, so the two writes of the address are ordered. The
graph is RC11-consistent, race-free, in the general fragment of locks with the end byte ordered,
outside `FVM.Libraries.Memory.Binding.DRF.Graph`'s fragment (`reuse_not_scSync`), and its end byte
is written once (`reuse_once`, checked by `ordOnceB`), which orders its atomic accesses
(`Graph.OrdOnce.ordFreeAtomic`) and, with race freedom, the end byte (`reuse_ord`). DRF-SC with
locks then makes it SC-consistent (`reuse_sc`).

**DRF-SC applies to the program, its hypotheses proved.**
* Under the race rule, over memories that start at `0` (`reuse_rule`, `drf_sc_ruleA`): the
  program's executions under the rule that are SC have no race (`reuse_ruleFree`), since the
  allocation's read of `1` can only read the free, the initial value being `0`. The end byte's
  order comes from the lemma for locations written once, with no consistency asked.
* As a lock program (`reuseW_prog`, `drf_sc_lockProgA`): `LockProg` takes a rule for sourceless
  reads only, and under `Sourceless.forbidden` a record check of a live block would need an
  initialising write, so the program is the free and the reuse alone (`reuseW`). Its SC graphs
  have no conflict (`reuseW_lockFree`): the allocation's read can only read the free.

**Outside the fragment the lemma's hypothesis fails.** Release/acquire store buffering through two
flags written once (`sbRA`) is RC11-consistent, race-free, in the fragment of locks with both flags
ordered, and not SC; each acquiring read sees the initial value, so it is not ordered and not
written once (`sbRA_not_once`). Nor are the lock graphs of `FVM.Tests.Memory.Binding.DRF.LockOut`
(`peek_not_once`, `steal_not_once`, `counterL_not_once`): a location written once orders its atomic
accesses, so a race-free graph of the fragment written once is ordered (`not_ordOnce`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (atomicB atomicB_iff raceFree_of_check raceFreeA_of_check not_scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF.LockReuse

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF

/-! ## Deciding a location written once -/

section Check
variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-- **Locations written once, decided** on the events `evs`, gate reads `gs`, each read of the
flag synchronising with its source (the second case of `OrdOnce.rf`). -/
def ordOnceB (G : Graph Md X V O) (evs : List Eid) (ord : X → Bool) (gs : List Eid) : Bool :=
  evs.all (fun a => evs.all fun b =>
    !(ordAccB G ord a && sameLocB G a b && atomicB G a && atomicB G b && isWB G a && isWB G b) ||
      decide (a = b)) &&
  evs.all fun r =>
    !(ordAccB G ord r && !decide (r ∈ gs) && atomicB G r && !isWB G r) ||
      match G.rf r with
      | some w => atomicB G w &&
          (G.lab w).any (fun l => l.isW && l.md ModeClass.atomic && l.md ModeClass.rel) &&
          (G.lab r).any Lab.AcqR
      | none => false

theorem ordOnce_of_check {evs : List Eid} {ord : X → Bool} {gs : List Eid}
    (hevs : ∀ e, G.mem e → e ∈ evs) (h : ordOnceB G evs ord gs = true) :
    G.OrdOnce ord (· ∈ gs) := by
  simp only [ordOnceB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a b ho hl hAa hAb hWa hWb => ?_, fun r ho kr hAr hR => ?_⟩
  · have := h1 a (hevs a ho.mem) b (hevs b (mem_of_has hAb))
    simpa [ordAccB_iff.mpr ho, sameLocB_iff.mpr hl, atomicB_iff.mpr hAa, atomicB_iff.mpr hAb,
      isWB_iff.mpr hWa, isWB_iff.mpr hWb] using this
  · have := h2 r (hevs r ho.mem)
    have hR' : isWB G r = false := by
      cases hw : isWB G r
      · rfl
      · exact absurd (isWB_iff.mp hw) hR
    simp only [ordAccB_iff.mpr ho, atomicB_iff.mpr hAr, hR', kr, decide_false, Bool.not_false,
      Bool.and_true, Bool.not_true, Bool.false_or] at this
    cases hrf : G.rf r with
    | none => rw [hrf] at this; cases this
    | some w =>
      rw [hrf] at this
      simp only [Bool.and_eq_true] at this
      exact .inl ⟨w, rfl, atomicB_iff.mp this.1.1,
        .inr ⟨(has_iff _ _).mpr this.1.2, (has_iff _ _).mpr this.2⟩⟩

end Check

/-! ## A block freed and reused -/

/-- thread `0` checks the block live, writes the address, frees the block; thread `1` reads the
block gone with acquire, checks its own block live, writes the address -/
def reuseThr : Thr :=
  [[.rd .na 3 0, .wr .na 0 1, .wr .rel 3 1], [.rd .acq 3 1, .rd .na 4 0, .wr .na 0 2]]
/-- the allocation reads the free; the record checks read the initial values -/
def reuseRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨0, 2⟩)]
/-- the address written by the first thread, then by the second -/
def reuseCo : List (Eid × Eid) := [(⟨0, 1⟩, ⟨1, 2⟩)]
/-- the graph of a reused block -/
abbrev reuse : FVM.Tests.Concurrency.Model.Gr := mkG reuseThr reuseRf reuseCo

theorem reuse_wf : reuse.Wf := wfB_iff.mp (by decide +kernel)
theorem reuse_rc11 : rc11.cons .anyValue reuse :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem reuse_free : reuse.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem reuse_freeA : reuse.RaceFreeA RC11.rs11 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)
theorem reuse_lock : reuse.LockSync ordM (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
/-- the free releases and the allocation acquires without being SC: outside
`FVM.Libraries.Memory.Binding.DRF.Graph`'s fragment -/
theorem reuse_not_scSync : ¬ reuse.ScSync := not_scSync_of_check (by decide +kernel)

/-- **The end byte is written once**: one releasing write, read by the allocation with acquire. -/
theorem reuse_once : reuse.OrdOnce ordM (· ∈ ([] : List Eid)) :=
  ordOnce_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)

/-- **The end byte is ordered**, by the lemma for locations written once and race freedom. -/
theorem reuse_ord : reuse.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  (reuse_once.ordFreeAtomic rs11_lock.toRsOk reuse_wf reuse_lock.toLockModes
    reuse_lock.nap.ordNap).ordFree reuse_free

/-- The order checker agrees. -/
example : reuse.OrdFree RC11.rs11 ordM (· ∈ ([] : List Eid)) :=
  ordFree_of_check (by decide +kernel) (by decide +kernel)

/-- **DRF-SC with locks on the reused block**: SC-consistent. -/
theorem reuse_sc : sc.cons .anyValue reuse :=
  drf_sc_lock_nogateA rs11_lock reuse_wf reuse_rc11 reuse_lock.toLockModes reuse_ord reuse_free
    reuse_freeA.rfApartFree fun _ h => by cases h

/-- The checker agrees. -/
example : sc.cons .anyValue reuse := cons_of_check (by decide +kernel) (by decide +kernel)

/-! ## The reused block under the race rule, over memories that start at `0` -/

/-- **The label functions of the reuse program**: the record checks read any value; the
allocation's read sees the block gone (a judgement of the address layout drops the runs where it
does not). -/
def reuseRuns (F : Eid → Option L) : Prop :=
  ∀ e l, F e = some l →
    (e = ⟨0, 0⟩ ∧ ∃ v, l = .rd .na 3 v) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .na 0 1) ∨
      (e = ⟨0, 2⟩ ∧ l = .wr .rel 3 1) ∨ (e = ⟨1, 0⟩ ∧ l = .rd .acq 3 1) ∨
      (e = ⟨1, 1⟩ ∧ ∃ v, l = .rd .na 4 v) ∨ (e = ⟨1, 2⟩ ∧ l = .wr .na 0 2)

theorem reuse_runs : reuseRuns reuse.lab := by
  rintro ⟨t, k⟩ l hl
  rcases t with _ | _ | t <;> rcases k with _ | _ | _ | k <;>
    simp [Graph.lab, mkG, reuseThr] at hl <;> subst hl
  · exact .inl ⟨rfl, 0, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, 0, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))

/-- A label that does not write makes no write. -/
theorem not_isW_of_lab {H : FVM.Tests.Concurrency.Model.Gr} {e : Eid} {l : L} (h : H.lab e = some l) (hl : l.isW = false) :
    ¬ H.isW e := fun ⟨l', h', hw⟩ => by
  rw [h] at h'; cases h'; rw [hl] at hw; cases hw

/-- **The executions of the reuse program under the race rule that are SC, over memories that start
at `0`, have no race of either kind.** The allocation's read of `1` races with nothing: the end
byte's writes are the free alone, atomic as the read is. So it keeps its source, which can only be
the free, since the initial value is `0`; it synchronises with it, and that orders the two writes
of the address. The other pairs are a thread's own accesses, or reads, or atomic. -/
theorem reuse_ruleFree (ok : L → Prop) :
    ScRuleGateFreeA reuseRuns (fun _ _ => False) (.init fun _ => 0) RC11.rs11 ok
      ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons := by
  intro H hP hW hok _ _
  refine raceFreeA_iff.mpr ⟨?_, Graph.apartFree_of (fun _ _ => rfl) _⟩
  -- each access, by location
  have hcase : ∀ e x, H.loc? e = some x →
      (e = ⟨0, 1⟩ ∧ x = 0 ∧ H.lab e = some (.wr .na 0 1)) ∨
      (e = ⟨1, 2⟩ ∧ x = 0 ∧ H.lab e = some (.wr .na 0 2)) ∨
      (e = ⟨0, 0⟩ ∧ x = 3 ∧ ∃ v, H.lab e = some (.rd .na 3 v)) ∨
      (e = ⟨0, 2⟩ ∧ x = 3 ∧ H.lab e = some (.wr .rel 3 1)) ∨
      (e = ⟨1, 0⟩ ∧ x = 3 ∧ H.lab e = some (.rd .acq 3 1)) ∨
      (e = ⟨1, 1⟩ ∧ x = 4 ∧ ∃ v, H.lab e = some (.rd .na 4 v)) := by
    intro e x he
    unfold Graph.loc? at he
    cases hl : H.lab e with
    | none => rw [hl] at he; cases he
    | some l =>
      rw [hl] at he
      rcases hP e l hl with ⟨rfl, v, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨rfl, by simpa [Lab.loc?] using he.symm, v, rfl⟩))
      · exact .inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩
      · exact .inr (.inr (.inr (.inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, by simpa [Lab.loc?] using he.symm, v, rfl⟩))))
      · exact .inr (.inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩)
  -- the allocation's read races with nothing: it and the end byte's writes are atomic
  have hnr : H.lab ⟨1, 0⟩ = some (.rd .acq 3 1) →
      ¬ H.RacyRead ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ := by
    rintro hr1 ⟨-, a', b', ha', hb', hr⟩
    obtain ⟨-, -, -, hat', -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) _ a' b')
    have hat1 : ∀ c, (c = ⟨1, 0⟩ ∨ H.MaySee ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ c) →
        H.IsAtomic c := by
      rintro c (rfl | ⟨hWc, ⟨z, h1, h2⟩, -⟩)
      · exact ⟨_, hr1, rfl⟩
      · have hz : z = 3 := by simp [Graph.loc?, hr1, Lab.loc?] at h1; omega
        subst hz
        rcases hcase c 3 h2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, v, hl⟩ | ⟨-, -, hl⟩ |
          ⟨-, -, hl⟩ | ⟨-, h, -⟩
        · cases h
        · cases h
        · exact absurd hWc (not_isW_of_lab hl rfl)
        · exact ⟨_, hl, rfl⟩
        · exact ⟨_, hl, rfl⟩
        · cases h
    exact hat' ⟨hat1 a' ha', hat1 b' hb'⟩
  -- so it keeps its source, the free, which synchronises with it
  have horder : H.mem ⟨1, 2⟩ → (RC11.hb RC11.rs11).den H ⟨0, 1⟩ ⟨1, 2⟩ := by
    intro hm12
    have hm10 : H.mem ⟨1, 0⟩ := (Graph.mem_iff (G := H) ⟨1, 0⟩).mpr
      (Nat.lt_of_le_of_lt (Nat.zero_le 2) ((Graph.mem_iff (G := H) ⟨1, 2⟩).mp hm12))
    have hr1 : H.lab ⟨1, 0⟩ = some (.rd .acq 3 1) := by
      obtain ⟨l0, hl0⟩ := Option.isSome_iff_exists.mp hm10
      rcases hP _ l0 hl0 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      all_goals first | exact hl0 | simp at h
    obtain ⟨-, G'', -, ⟨-, hrf, hlab⟩, hc⟩ := hok
    have hn := hnr hr1
    have hiv : G''.InitVal fun _ => 0 := hc.2
    have hl'' : G''.lab ⟨1, 0⟩ = some (.rd .acq 3 1) := by
      rw [(hlab _).resolve_right fun ⟨hs, _⟩ => hn hs, hr1]
    cases hsrc : H.rf ⟨1, 0⟩ with
    | none =>
      have := hiv ⟨1, 0⟩ 3 1 (by rw [hrf _ hn, hsrc]) (by simp [Graph.loc?, hl'', Lab.loc?])
        (by simp [hl'', Lab.rval?])
      cases this
    | some w =>
      obtain ⟨-, ⟨lw, hlw, hW'⟩, z, hz1, hz2⟩ := hW.rf_dom _ _ hsrc
      rcases hP w lw hlw with ⟨rfl, v, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ |
        ⟨rfl, rfl⟩
      · cases hW'
      · simp [Graph.loc?, hr1, hlw, Lab.loc?] at hz1 hz2 <;> omega
      · exact RC11.hb_of_mp (w := ⟨0, 2⟩) (r := ⟨1, 0⟩) (sb_po ⟨rfl, by decide, mem_of_lab hlw⟩)
          (RC11.sw_of_rf (RC11.rs11_refl hlw rfl) hlw rfl hr1 rfl rfl hsrc rfl)
          (sb_po ⟨rfl, by decide, hm12⟩)
      · cases hW'
      · cases hW'
      · simp [Graph.loc?, hr1, hlw, Lab.loc?] at hz1 hz2 <;> omega
  -- the pairs that may race: the address writes, ordered; the record check before the free
  rintro ⟨a, b, hne, ⟨x, hxa, hxb⟩, hw, hat, hab, hba⟩
  rcases hcase a x hxa with ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', va, la⟩ |
      ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', va, la⟩ <;>
    rcases hcase b x hxb with ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', vb, lb⟩ |
      ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', vb, lb⟩ <;>
    first
      | omega
      | exact hne rfl
      | exact hat ⟨⟨_, la, rfl⟩, ⟨_, lb, rfl⟩⟩
      | exact hw.elim (not_isW_of_lab la rfl) (not_isW_of_lab lb rfl)
      | exact hab (horder (mem_of_lab lb))
      | exact hba (horder (mem_of_lab la))
      | exact hab (RC11.po_sub_hb _ _ _ (sb_po ⟨rfl, by decide, mem_of_lab lb⟩))
      | exact hba (RC11.po_sub_hb _ _ _ (sb_po ⟨rfl, by decide, mem_of_lab la⟩))

/-- `reuse` is in the general fragment of locks with no gate read. -/
theorem reuse_lock' : reuse.LockModes ordM (fun _ => False) := by
  have : (· ∈ ([] : List Eid)) = fun _ => False := funext fun _ => by simp
  rw [← this]; exact reuse_lock.toLockModes

/-- **DRF-SC under the race rule applies to the reuse program** (`drf_sc_ruleA`, over memories
that start at `0`): its executions under the rule that are SC have no race (`reuse_ruleFree`), so
its execution `reuse`, in the fragment, its end byte ordered by the lemma for locations written
once, has none and is SC. -/
theorem reuse_rule (ok : L → Prop) : reuse.RaceFreeA RC11.rs11 ∧ sc.cons .anyValue reuse := by
  have hno := reuse_free.not_racyRead_of (Graph.apartFree_of (fun _ _ => rfl) _)
  have hc : reuse.RaceValOk ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons
      ((RC11.hb RC11.rs11).den reuse) ok :=
    (raceValOk_iff (InitConv.readsEvents_rc11 _ _) reuse_wf hno).mpr
      ⟨⟨reuse_rc11, initVal_of_initB (by decide +kernel)⟩, trivial⟩
  have hnone : (· ∈ ([] : List Eid)) = fun _ => False := funext fun _ => by simp
  have honce : reuse.OrdOnce ordM (fun _ => False) := by rw [← hnone]; exact reuse_once
  have r := drf_sc_ruleA (.init fun _ => 0) reuseRuns (fun _ _ => False) rs11_lock rs11_rule
    (reuse_ruleFree ok) reuse_runs reuse_wf hc reuse_lock'
    (honce.ordFreeAtomic rs11_lock.toRsOk reuse_wf reuse_lock' reuse_lock.nap.ordNap) (.inl rfl)
  exact ⟨r.1, (InitConv.scOn_none_iff.mp r.2.2.2.2).1.1⟩

/-! ## The reused block as a lock program, every read sourced

`LockProg` takes a rule for sourceless reads only, not initial values. Under `.forbidden` a record
check of a live block would need an initialising write, so the program is the free and the reuse
alone (`reuseW`): thread `0` writes the address and frees the block; thread `1` allocates over it,
reading the end byte gone with acquire, and writes the address. -/

/-- thread `0` writes the address and frees the block; thread `1` reads the block gone with
acquire and writes the address -/
def reuseWThr : Thr := [[.wr .na 0 1, .wr .rel 3 1], [.rd .acq 3 1, .wr .na 0 2]]
/-- the reused block without the record checks -/
abbrev reuseW : FVM.Tests.Concurrency.Model.Gr := mkG reuseWThr [(⟨1, 0⟩, ⟨0, 1⟩)] [(⟨0, 0⟩, ⟨1, 1⟩)]

theorem reuseW_wf : reuseW.Wf := wfB_iff.mp (by decide +kernel)
theorem reuseW_rc11 : rc11.cons .forbidden reuseW :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem reuseW_lock : reuseW.LockModes ordM (fun _ => False) := by
  have : (· ∈ ([] : List Eid)) = fun _ => False := funext fun _ => by simp
  rw [← this]; exact lockModes_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)

/-- **The label functions of the program without record checks.** -/
def reuseWRuns (F : Eid → Option L) : Prop :=
  ∀ e l, F e = some l →
    (e = ⟨0, 0⟩ ∧ l = .wr .na 0 1) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .rel 3 1) ∨
      (e = ⟨1, 0⟩ ∧ l = .rd .acq 3 1) ∨ (e = ⟨1, 1⟩ ∧ l = .wr .na 0 2)

/-- **The program without record checks**: closed under closed prefixes, and receptive at no
read, since its read acquires. -/
def reuseWProg : LockProg Mo Nat Nat Empty where
  runs := reuseWRuns
  closed _ _ hr _ _ := fun e l hl => hr e l (lab_of_restrict hl).2
  recv L m l hL hm _ _ hR hna := by
    exfalso
    rcases hL m l hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hR <;> cases hna

theorem reuseW_runs : reuseWRuns reuseW.lab := by
  rintro ⟨t, k⟩ l hl
  rcases t with _ | _ | t <;> rcases k with _ | _ | k <;>
    simp [Graph.lab, mkG, reuseWThr] at hl <;> subst hl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- **The SC graphs of the program without record checks have no conflict of either kind.** Every
read has a source, and the allocation's read of the end byte can only read the free, the end
byte's one write; it synchronises with it, which orders the end byte's accesses and the two
writes of the address. -/
theorem reuseW_lockFree : reuseWProg.ScLockFreeA RC11.rs11 ordM .forbidden := by
  intro H hP hW hsc
  have hcase : ∀ e x, H.loc? e = some x →
      (e = ⟨0, 0⟩ ∧ x = 0 ∧ H.lab e = some (.wr .na 0 1)) ∨
      (e = ⟨0, 1⟩ ∧ x = 3 ∧ H.lab e = some (.wr .rel 3 1)) ∨
      (e = ⟨1, 0⟩ ∧ x = 3 ∧ H.lab e = some (.rd .acq 3 1)) ∨
      (e = ⟨1, 1⟩ ∧ x = 0 ∧ H.lab e = some (.wr .na 0 2)) := by
    intro e x he
    unfold Graph.loc? at he
    cases hl : H.lab e with
    | none => rw [hl] at he; cases he
    | some l =>
      rw [hl] at he
      rcases hP e l hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩
      · exact .inr (.inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩))
      · exact .inr (.inr (.inr ⟨rfl, by simpa [Lab.loc?] using he.symm, rfl⟩))
  -- the allocation's read reads the free, the end byte's one write
  have hsrc1 : H.lab ⟨1, 0⟩ = some (.rd .acq 3 1) →
      H.rf ⟨1, 0⟩ = some ⟨0, 1⟩ ∧ H.lab ⟨0, 1⟩ = some (.wr .rel 3 1) := by
    intro hr1
    cases hsrc : H.rf ⟨1, 0⟩ with
    | none =>
      have := hsc.2.1 ⟨1, 0⟩ ⟨_, hr1, rfl⟩
      rw [hsrc] at this; cases this
    | some w =>
      obtain ⟨-, ⟨lw, hlw, hW'⟩, z, hz1, hz2⟩ := hW.rf_dom _ _ hsrc
      rcases hP w lw hlw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Graph.loc?, hr1, hlw, Lab.loc?] at hz1 hz2 <;> omega
      · exact ⟨rfl, hlw⟩
      · cases hW'
      · simp [Graph.loc?, hr1, hlw, Lab.loc?] at hz1 hz2 <;> omega
  -- which synchronises with it
  have hsw' : ∀ hr1 : H.lab ⟨1, 0⟩ = some (.rd .acq 3 1),
      (RC11.sw RC11.rs11).den H ⟨0, 1⟩ ⟨1, 0⟩ := fun hr1 =>
    RC11.sw_of_rf (RC11.rs11_refl (hsrc1 hr1).2 rfl) (hsrc1 hr1).2 rfl hr1 rfl rfl (hsrc1 hr1).1 rfl
  have hsw : H.lab ⟨1, 0⟩ = some (.rd .acq 3 1) → (RC11.hb RC11.rs11).den H ⟨0, 1⟩ ⟨1, 0⟩ :=
    fun hr1 => .single (.inr (hsw' hr1))
  have hr1 : H.mem ⟨1, 1⟩ → H.lab ⟨1, 0⟩ = some (.rd .acq 3 1) := fun hm11 => by
    have hm10 : H.mem ⟨1, 0⟩ := (Graph.mem_iff (G := H) ⟨1, 0⟩).mpr
      (Nat.lt_of_le_of_lt (Nat.zero_le 1) ((Graph.mem_iff (G := H) ⟨1, 1⟩).mp hm11))
    obtain ⟨l0, hl0⟩ := Option.isSome_iff_exists.mp hm10
    rcases hP _ l0 hl0 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
    all_goals first | exact hl0 | simp at h
  -- so the two writes of the address are ordered
  have horder : H.mem ⟨1, 1⟩ → (RC11.hb RC11.rs11).den H ⟨0, 0⟩ ⟨1, 1⟩ := fun hm11 =>
    RC11.hb_of_mp (w := ⟨0, 1⟩) (r := ⟨1, 0⟩)
      (sb_po ⟨rfl, by decide, mem_of_lab (hsrc1 (hr1 hm11)).2⟩) (hsw' (hr1 hm11))
      (sb_po ⟨rfl, by decide, hm11⟩)
  refine lockFreeA_iff.mpr ⟨lockFree_iff.mpr ⟨?_, ?_⟩, Graph.apartFree_of (fun _ _ => rfl) _⟩
  · rintro ⟨a, b, hne, ⟨x, hxa, hxb⟩, -, hat, hab, hba⟩
    rcases hcase a x hxa with ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', la⟩ |
        ⟨rfl, hxa', la⟩ <;>
      rcases hcase b x hxb with ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', lb⟩ |
        ⟨rfl, hxb', lb⟩ <;>
      first
        | omega
        | exact hne rfl
        | exact hat ⟨⟨_, la, rfl⟩, ⟨_, lb, rfl⟩⟩
        | exact hab (horder (mem_of_lab lb))
        | exact hba (horder (mem_of_lab la))
  · rintro a b hne ⟨x, hxa, hxb⟩ - ⟨y, hya, hoy⟩ - -
    have hxy : x = y := Option.some.inj (hxa.symm.trans hya)
    subst hxy
    have hx3 : x = 3 := by simpa [ordM] using hoy
    rcases hcase a x hxa with ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', la⟩ | ⟨rfl, hxa', la⟩ |
        ⟨rfl, hxa', la⟩ <;>
      rcases hcase b x hxb with ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', lb⟩ | ⟨rfl, hxb', lb⟩ |
        ⟨rfl, hxb', lb⟩ <;>
      first
        | omega
        | exact absurd rfl hne
        | exact .inl (hsw lb)
        | exact .inr (hsw la)

/-- **DRF-SC with locks applies to the program without record checks** (`drf_sc_lockProgA`): its
SC graphs have no conflict (`reuseW_lockFree`), so its RC11-consistent graph `reuseW`, in the
fragment with the end byte ordered, has none and is SC. -/
theorem reuseW_prog : reuseW.LockFreeA RC11.rs11 ordM ∧ sc.cons .forbidden reuseW :=
  drf_sc_lockProgA reuseWProg rs11_lock reuseW_lockFree reuseW_runs reuseW_wf reuseW_rc11
    reuseW_lock

/-! ## Outside the fragment -/

/-- **A race-free graph of the fragment that is not ordered is not written once**: a location
written once orders its atomic accesses (`Graph.OrdOnce.ordFreeAtomic`), and race freedom the
others. -/
theorem not_ordOnce {G : FVM.Tests.Concurrency.Model.Gr} {ord : Nat → Bool} {gate : Eid → Prop} (hG : G.Wf)
    (hsync : G.LockSync ord gate) (hfree : G.RaceFree RC11.rs11)
    (hn : ¬ G.OrdFree RC11.rs11 ord gate) : ¬ G.OrdOnce ord gate := fun h =>
  hn ((h.ordFreeAtomic rs11_lock.toRsOk hG hsync.toLockModes hsync.nap.ordNap).ordFree hfree)

/-- the two flags `3` and `4` are the ordered locations -/
def ordF (x : Nat) : Bool := x == 3 || x == 4

/-- store buffering through two flags: each thread raises its flag with release, then reads the
other's with acquire and sees it down -/
def sbRAThr : Thr := [initW [3, 4] 2, [.wr .rel 3 1, .rd .acq 4 0], [.wr .rel 4 1, .rd .acq 3 0]]
/-- each flag read sees the initial value -/
def sbRARf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]
/-- each flag raised after its initial value -/
def sbRACo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]
/-- release/acquire store buffering -/
abbrev sbRA : FVM.Tests.Concurrency.Model.Gr := mkG sbRAThr sbRARf sbRACo

theorem sbRA_wf : sbRA.Wf := wfB_iff.mp (by decide +kernel)
theorem sbRA_rc11 : rc11.cons .forbidden sbRA :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem sbRA_free : sbRA.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
theorem sbRA_lock : sbRA.LockSync ordF (· ∈ ([] : List Eid)) :=
  lockSync_of_check (fun e he => (mem_events e).mpr he) (by decide +kernel)
theorem sbRA_not_ord : ¬ sbRA.OrdFree RC11.rs11 ordF (· ∈ ([] : List Eid)) :=
  not_ordFree_of_check (by decide +kernel) (by decide +kernel)
/-- release/acquire store buffering is not SC -/
theorem sbRA_not_sc : ¬ sc.cons .forbidden sbRA :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- **Release/acquire store buffering is not written once**: its acquiring reads see the initial
values. -/
theorem sbRA_not_once : ¬ sbRA.OrdOnce ordF (· ∈ ([] : List Eid)) :=
  not_ordOnce sbRA_wf sbRA_lock sbRA_free sbRA_not_ord

/-- `peek`'s lock word is not written once: its take does not release. -/
theorem peek_not_once : ¬ peek.OrdOnce ordM (· ∈ ([] : List Eid)) :=
  not_ordOnce (wfB_iff.mp (by decide +kernel)) peek_lock peek_free peek_not_ord

/-- `steal`'s lock word is not written once: a take and an exchange write it. -/
theorem steal_not_once : ¬ steal.OrdOnce ordM (· ∈ ([] : List Eid)) :=
  not_ordOnce (wfB_iff.mp (by decide +kernel)) steal_lock steal_free steal_not_ord

/-- `counterL`'s counter is not written once: two increments write it. -/
theorem counterL_not_once : ¬ counterL.OrdOnce ordM (· ∈ ([] : List Eid)) :=
  not_ordOnce (wfB_iff.mp (by decide +kernel)) counterL_lock counterL_free counterL_not_ord

end FVM.Tests.Memory.Binding.DRF.LockReuse
