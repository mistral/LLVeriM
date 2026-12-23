import FVM.Libraries.Memory.Binding.DRF.Rule
import FVM.Tests.Memory.Binding.DRF.LockCheck

/-!
# Tests of `DRF.Rule` and `DRF.LockChain`: a contended mutex under the race rule

Thread `0` writes `x := 0` (location `0`) and `m := 0` (location `3`, the lock word, the only
ordered location, `ordM`) plainly, then spawns threads `1` and `2` (`initW`). Each thread tries to
take `m` until it succeeds: a failed attempt is an acquire read of a non-zero value of `m`, a gate
read (`mgate`); a take is an acquire update of `m` from `0` to the thread's number. Then the
critical section (thread `1` writes `x := 1`, thread `2` reads `x`), then the unlock, a release
update of `m` from the thread's number back to `0` (it reads its own take; an unlock of a lock the
thread does not hold is an error, so no run has one). Memories hold no initial value: every read
has a source (`Sourceless.forbidden`); the rule's value for a racing read is `7` (`Lab.ReadsVal 7`).

* **The program** (`mutexRuns`): the label functions whose events have the labels above, each event
  of a thread after its spawn, a take after failed attempts only, the critical section right after
  the take, the unlock right after it. Any number of failed attempts, any value read in the critical
  section, any prefix.
* **Its executions under the rule that are SC but at their gate reads are race-free**
  (`mutex_free`): the only candidate race is between the two critical sections; each take reads a
  write of `0` (the initialisation or an unlock), and SC on the takes and unlocks rules out a take
  reading its own thread's unlock and both takes reading the initialisation; so one thread's take
  reads the other's unlock, which synchronises.
* **The locks are built from updates** (`mutex_ordUpd`) in every graph of the program whose takes
  and unlocks read the values they name, so the order holds of every execution RC11 accepts under
  the rule (`Graph.OrdUpd.ordFree_rule`). DRF-SC with locks and gate reads then holds of every
  execution of the program under the rule (`mutex_drf`, on `drf_sc_ruleA`), and its
  critical section never reads the rule's value (`crit_not_rule`).
* **A contended execution** (`contended`): thread `2` fails once (reading thread `1`'s take), then
  takes `m` from thread `1`'s unlock and reads `x = 1`. DRF-SC with locks and gate reads under the
  rule (`drf_sc_ruleA`): race-free, ordered, SC once the failed attempt is removed
  (`contended_drf`).
* **The critical section never reads the rule's value** (`contended7_not_rc11`): the same execution
  with thread `2` reading `x = 7` and no source is not accepted by RC11 under the rule, since the
  theorem makes it race-free, so its read must have a source.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check)

namespace FVM.Tests.Memory.Binding.DRF.LockRule

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF

/-! ## The program -/

/-- **A failed attempt to take `m`**: an acquire read of a non-zero value of `m`. -/
def mgate (F : Eid → Option L) (e : Eid) : Prop := ∃ v, v ≠ 0 ∧ F e = some (.rd .acq 3 v)

/-- the critical-section access of thread `t`: thread `1` writes `x := 1`, thread `2` reads `x` -/
def Crit (t : Nat) (l : L) : Prop := (t = 1 ∧ l = .wr .na 0 1) ∨ (t = 2 ∧ ∃ u, l = .rd .na 0 u)

/-- **The label `l` of the event `e` of thread `1` or `2`** in a run: after the thread's spawn, a
failed attempt; a take after failed attempts only; the critical section right after the take; the
unlock right after the critical section. -/
def MEv (F : Eid → Option L) (e : Eid) (l : L) : Prop :=
  (e.tid = 1 ∨ e.tid = 2) ∧ F ⟨0, e.tid + 1⟩ = some (.spawn e.tid) ∧
    ((∃ v, v ≠ 0 ∧ l = .rd .acq 3 v) ∨
      (l = .upd .acq 3 0 e.tid ∧ ∀ j, j < e.idx → mgate F ⟨e.tid, j⟩) ∨
      (Crit e.tid l ∧ 0 < e.idx ∧ F ⟨e.tid, e.idx - 1⟩ = some (.upd .acq 3 0 e.tid)) ∨
      (l = .upd .rel 3 e.tid 0 ∧ 0 < e.idx ∧ ∃ c, Crit e.tid c ∧ F ⟨e.tid, e.idx - 1⟩ = some c))

/-- **The label functions of the mutex program's runs.** -/
def mutexRuns (F : Eid → Option L) : Prop :=
  ∀ e l, F e = some l →
    (e = ⟨0, 0⟩ ∧ l = .wr .na 0 0) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .na 3 0) ∨
      (e = ⟨0, 2⟩ ∧ l = .spawn 1) ∨ (e = ⟨0, 3⟩ ∧ l = .spawn 2) ∨ MEv F e l

/-! ## Facts of the program's graphs -/

section Facts
variable {H : FVM.Tests.Concurrency.Model.Gr} (hP : mutexRuns H.lab)
include hP

/-- An event of thread `0` is one of its four. -/
theorem tid0 {e : Eid} {l : L} (hl : H.lab e = some l) (h0 : e.tid = 0) :
    (e = ⟨0, 0⟩ ∧ l = .wr .na 0 0) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .na 3 0) ∨
      (e = ⟨0, 2⟩ ∧ l = .spawn 1) ∨ (e = ⟨0, 3⟩ ∧ l = .spawn 2) := by
  rcases hP e l hl with h | h | h | h | ⟨ht, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · omega

/-- An event of another thread is one of thread `1` or `2`. -/
theorem mev {e : Eid} {l : L} (hl : H.lab e = some l) (h0 : e.tid ≠ 0) : MEv H.lab e l := by
  rcases hP e l hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
  all_goals first | exact absurd rfl h0 | exact h

/-- **Thread `0`'s writes come before every event of threads `1` and `2`** in program order,
through the spawns. -/
theorem init_po {e : Eid} {l : L} (hl : H.lab e = some l) (h0 : e.tid ≠ 0) {k : Nat} (hk : k ≤ 1) :
    H.po ⟨0, k⟩ e := by
  obtain ⟨ht, hsp, -⟩ := mev hP hl h0
  have h1 : H.sb ⟨0, k⟩ ⟨0, e.tid + 1⟩ := ⟨rfl, by show k < e.tid + 1; omega, mem_of_lab hsp⟩
  have h2 : H.spawnE ⟨0, e.tid + 1⟩ e := ⟨hsp, mem_of_lab hl⟩
  exact .tail (.single (Graph.poStep_iff_union.mpr (.inl h1))) (Graph.poStep_iff_union.mpr (.inr (.inl h2)))

/-- **A thread takes `m` once**: a take comes after failed attempts only. -/
theorem take_unique {t i i' : Nat} (h1 : H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t))
    (h2 : H.lab ⟨t, i'⟩ = some (.upd .acq 3 0 t)) : i = i' := by
  have key : ∀ {i i'}, H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t) →
      H.lab ⟨t, i'⟩ = some (.upd .acq 3 0 t) → ¬ i < i' := fun {i i'} h1 h2 hlt => by
    rcases hP _ _ h2 with ⟨-, hl⟩ | ⟨-, hl⟩ | ⟨-, hl⟩ | ⟨-, hl⟩ | ⟨-, -, hm⟩
    · cases hl
    · cases hl
    · cases hl
    · cases hl
    rcases hm with ⟨v, -, h⟩ | ⟨-, hg⟩ | ⟨⟨_, h⟩ | ⟨_, u, h⟩, -⟩ | ⟨h, -⟩
    · cases h
    · obtain ⟨v, -, hv⟩ := hg i hlt; rw [h1] at hv; cases hv
    · cases h
    · cases h
    · cases h
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exact absurd h (key h1 h2)
  · exact h
  · exact absurd h (key h2 h1)

/-- **An access of thread `1` or `2`** is an atomic access to `m`, or the critical section, right
after the take. -/
theorem loc_cases {e : Eid} {l : L} {x : Nat} (hl : H.lab e = some l) (h0 : e.tid ≠ 0)
    (hx : l.loc? = some x) : (x = 3 ∧ l.md ModeClass.atomic = true) ∨
      (x = 0 ∧ Crit e.tid l ∧ 0 < e.idx ∧
        H.lab ⟨e.tid, e.idx - 1⟩ = some (.upd .acq 3 0 e.tid)) := by
  obtain ⟨-, -, hm⟩ := mev hP hl h0
  rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨hc, hi, ht⟩ | ⟨rfl, -⟩
  · simp only [Lab.loc?, Option.some.injEq] at hx; exact .inl ⟨hx.symm, rfl⟩
  · simp only [Lab.loc?, Option.some.injEq] at hx; exact .inl ⟨hx.symm, rfl⟩
  · refine .inr ⟨?_, hc, hi, ht⟩
    rcases hc with ⟨-, rfl⟩ | ⟨-, u, rfl⟩ <;> simp only [Lab.loc?, Option.some.injEq] at hx <;>
      exact hx.symm
  · simp only [Lab.loc?, Option.some.injEq] at hx; exact .inl ⟨hx.symm, rfl⟩

/-- **The accesses to `m`**: thread `0`'s initialisation, or atomic accesses of threads `1`
and `2`. -/
theorem at_m {e : Eid} (he : H.loc? e = some 3) : e = ⟨0, 1⟩ ∨ (e.tid ≠ 0 ∧ H.IsAtomic e) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (mem_of_loc? he)
  have hx : l.loc? = some 3 := by simpa [Graph.loc?, hl] using he
  by_cases h0 : e.tid = 0
  · rcases tid0 hP hl h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [Lab.loc?]
  · rcases loc_cases hP hl h0 hx with ⟨-, ha⟩ | ⟨h, -⟩
    · exact .inr ⟨h0, l, hl, ha⟩
    · cases h

/-- **A write of `0` to `m`** is thread `0`'s initialisation or an unlock, right after the
critical section. -/
theorem zero_writer {w : Eid} {l : L} (hl : H.lab w = some l) (hx : l.loc? = some 3)
    (hv : l.wval? = some 0) : w = ⟨0, 1⟩ ∨ (w.tid ≠ 0 ∧ l = .upd .rel 3 w.tid 0 ∧ 0 < w.idx ∧
      ∃ c, Crit w.tid c ∧ H.lab ⟨w.tid, w.idx - 1⟩ = some c) := by
  by_cases h0 : w.tid = 0
  · rcases tid0 hP hl h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [Lab.loc?, Lab.wval?]
  · obtain ⟨ht, -, hm⟩ := mev hP hl h0
    rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, u, rfl⟩, -⟩ | ⟨rfl, hi, hc⟩
    · cases hv
    · simp only [Lab.wval?, Option.some.injEq] at hv; omega
    · simp [Lab.loc?] at hx
    · simp [Lab.loc?] at hx
    · exact .inr ⟨h0, rfl, hi, hc⟩

/-- **An unlock comes two events after its thread's take.** -/
theorem unlock_take {t j i : Nat} (hu : H.lab ⟨t, j⟩ = some (.upd .rel 3 t 0)) (hj : 0 < j)
    (hc : ∃ c, Crit t c ∧ H.lab ⟨t, j - 1⟩ = some c)
    (ht : H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t)) : i + 2 = j := by
  obtain ⟨c, hcr, hc⟩ := hc
  have h0 : t ≠ 0 := by rcases hcr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨-, -, hm⟩ := mev hP hc h0
  rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨-, hi, ht'⟩ | ⟨rfl, -⟩
  · rcases hcr with ⟨-, h⟩ | ⟨-, u, h⟩ <;> cases h
  · rcases hcr with ⟨-, h⟩ | ⟨-, u, h⟩ <;> cases h
  · have := take_unique hP ht ht'
    simp only at hi this; omega
  · rcases hcr with ⟨-, h⟩ | ⟨-, u, h⟩ <;> cases h

end Facts

/-- Two events of one thread are ordered by program order. -/
theorem sb_hb {G : FVM.Tests.Concurrency.Model.Gr} {a b : Eid} (ha : G.mem a) (hb : G.mem b) (ht : a.tid = b.tid)
    (hne : a ≠ b) : (RC11.hb RC11.rs11).den G a b ∨ (RC11.hb RC11.rs11).den G b a := by
  rcases Nat.lt_or_ge a.idx b.idx with h | h
  · exact .inl (RC11.po_sub_hb _ _ _ (sb_po ⟨ht, h, hb⟩))
  · have h' : b.idx < a.idx := by
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact h
      · exact absurd (by cases a; cases b; simp_all) hne
    exact .inr (RC11.po_sub_hb _ _ _ (sb_po ⟨ht.symm, h', ha⟩))

/-! ## The executions under the rule that are SC but at failed attempts are race-free -/

/-- happens-before over C++11's release sequence -/
abbrev hb11 (G : FVM.Tests.Concurrency.Model.Gr) : Rel := (RC11.hb RC11.rs11).den G

section Exec
variable {H : FVM.Tests.Concurrency.Model.Gr} (hP : mutexRuns H.lab)
include hP

/-- **A take does not race**: the only non-atomic access to `m` is its initialisation, before every
other access in program order. -/
theorem take_nr {t i : Nat} (ht : H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t)) :
    ¬ H.RacyRead (hb11 H) ⟨t, i⟩ := by
  have hm : H.loc? ⟨t, i⟩ = some 3 := by simp [Graph.loc?, ht, Lab.loc?]
  rintro ⟨-, a, b, ha, hb, hr⟩
  obtain ⟨hne, -, -, hat, hab, hba⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) _ a b)
  have hloc : ∀ c, (c = ⟨t, i⟩ ∨ H.MaySee (hb11 H) ⟨t, i⟩ c) → H.loc? c = some 3 := by
    rintro c (rfl | ⟨-, ⟨z, h1, h2⟩, -⟩)
    · exact hm
    · rw [hm] at h1; cases h1; exact h2
  have hpo : ∀ c, H.loc? c = some 3 → c.tid ≠ 0 → hb11 H ⟨0, 1⟩ c := fun c hc h0 => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (mem_of_loc? hc)
    exact RC11.po_sub_hb _ _ _ (init_po hP hl h0 (Nat.le_refl 1))
  rcases at_m hP (hloc a ha) with rfl | ⟨ha0, haa⟩ <;>
    rcases at_m hP (hloc b hb) with rfl | ⟨hb0, hba'⟩
  · exact hne rfl
  · exact hab (hpo b (hloc b hb) hb0)
  · exact hba (hpo a (hloc a ha) ha0)
  · exact hat ⟨haa, hba'⟩

/-- **A take reads a write of `0` to `m`**, the same in the revaluation, in an execution under the
rule whose revaluation is SC but at failed attempts (every read has a source). -/
theorem take_src {H' : FVM.Tests.Concurrency.Model.Gr} (hW' : H'.Wf)
    (hrev : H.RevalAt (H.RacyRead (hb11 H)) H')
    (hon : H'.ScOnO .forbidden (fun e => ¬ mgate H.lab e))
    {t i : Nat} (ht : H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t)) :
    ∃ s l, H.rf ⟨t, i⟩ = some s ∧ H'.rf ⟨t, i⟩ = some s ∧ H.lab s = some l ∧ l.loc? = some 3 ∧
      l.wval? = some 0 := by
  have hnr := take_nr hP ht
  have hsame := SameButRval.of_revalAt hrev
  have hrf' : H'.rf ⟨t, i⟩ = H.rf ⟨t, i⟩ := hrev.2.1 _ hnr
  have hlab' : H'.lab ⟨t, i⟩ = H.lab ⟨t, i⟩ := (hrev.2.2 _).resolve_right fun ⟨hs, _⟩ => hnr hs
  have hR' : H'.isR ⟨t, i⟩ := ⟨_, hlab'.trans ht, rfl⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hon.2.1 _ hR')
  have hval := hon.1 _ _ hs
  rw [hlab', ht, hsame.bind_wval] at hval
  obtain ⟨-, -, ⟨z, h1, h2⟩⟩ := hW'.rf_dom _ _ hs
  replace h1 := (hsame.loc_eq _).symm.trans h1
  replace h2 := (hsame.loc_eq _).symm.trans h2
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (mem_of_loc? h2)
  have hz : z = 3 := by simpa [Graph.loc?, ht, Lab.loc?] using h1.symm
  subst hz
  refine ⟨s, l, hrf' ▸ hs, hs, hl, by simpa [Graph.loc?, hl] using h2, ?_⟩
  simpa [hl, Lab.rval?] using hval.symm

/-- **A take that reads the other thread's unlock comes after its critical section**: the unlock
releases, the take acquires. -/
theorem sync_crit {t t' j i' k k' : Nat} (hu : H.lab ⟨t, j⟩ = some (.upd .rel 3 t 0)) (hj : 0 < j)
    (hc : ∃ c, Crit t c ∧ H.lab ⟨t, j - 1⟩ = some c)
    (hk : 0 < k) (htk : H.lab ⟨t, k - 1⟩ = some (.upd .acq 3 0 t))
    (ht' : H.lab ⟨t', i'⟩ = some (.upd .acq 3 0 t')) (hrf : H.rf ⟨t', i'⟩ = some ⟨t, j⟩)
    (hk' : i' < k') (hck' : H.mem ⟨t', k'⟩) : hb11 H ⟨t, k⟩ ⟨t', k'⟩ := by
  have := unlock_take hP hu hj hc htk
  exact RC11.hb_of_mp (w := ⟨t, j⟩) (r := ⟨t', i'⟩) (sb_po ⟨rfl, by show k < j; omega,
    mem_of_lab hu⟩) (RC11.sw_of_rf (RC11.rs11_refl hu rfl) hu rfl ht' rfl rfl hrf rfl)
    (sb_po ⟨rfl, hk', hck'⟩)

/-- **The two critical sections are ordered** in an execution of the program under the rule whose
revaluation is SC but at failed attempts: each take reads thread `0`'s initialisation or an unlock;
not its own thread's (which comes after it); not both the initialisation (the later take would read
past the earlier one); so one reads the other thread's unlock, which synchronises with it. -/
theorem crit_order {H' : FVM.Tests.Concurrency.Model.Gr} (hW' : H'.Wf) (hrev : H.RevalAt (H.RacyRead (hb11 H)) H')
    (hon : H'.ScOnO .forbidden (fun e => ¬ mgate H.lab e)) {k1 k2 : Nat}
    (hk1 : 0 < k1) (ht1 : H.lab ⟨1, k1 - 1⟩ = some (.upd .acq 3 0 1)) (hc1 : H.mem ⟨1, k1⟩)
    (hk2 : 0 < k2) (ht2 : H.lab ⟨2, k2 - 1⟩ = some (.upd .acq 3 0 2)) (hc2 : H.mem ⟨2, k2⟩) :
    hb11 H ⟨1, k1⟩ ⟨2, k2⟩ ∨ hb11 H ⟨2, k2⟩ ⟨1, k1⟩ := by
  have hsame := SameButRval.of_revalAt hrev
  have hpo : H'.po = H.po := hsame.po_eq
  have nogate : ∀ {e l}, H.lab e = some l → (∀ v, l ≠ .rd .acq 3 v) → ¬ mgate H.lab e :=
    fun hl hn ⟨v, _, hv⟩ => hn v (Option.some.inj (hl.symm.trans hv))
  have cyc : ∀ {a b}, ¬ mgate H.lab a → ¬ mgate H.lab b →
      (SC.ord : RE Mo Nat Nat Empty).den H' a b → (SC.ord : RE Mo Nat Nat Empty).den H' b a →
      False := fun ka kb h1 h2 => hon.2.2.1 _ (.tail (.single ⟨ka, kb, h1⟩) ⟨kb, ka, h2⟩)
  have kt1 := nogate ht1 fun v h => by cases h
  have kt2 := nogate ht2 fun v h => by cases h
  -- a take does not read its own thread's unlock, which comes after it
  have own : ∀ {t i : Nat} {s : Eid}, H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t) →
      H'.rf ⟨t, i⟩ = some s → s.tid = t → H.lab s = some (.upd .rel 3 s.tid 0) → 0 < s.idx →
      (∃ c, Crit s.tid c ∧ H.lab ⟨s.tid, s.idx - 1⟩ = some c) → False := by
    intro t i s ht hrf hst hu hj hc
    obtain ⟨st, sj⟩ := s
    simp only at hst hu hj hc
    subst hst
    have := unlock_take hP hu hj hc ht
    have hpo' : H'.po ⟨st, i⟩ ⟨st, sj⟩ := hpo ▸ sb_po ⟨rfl, by show i < sj; omega, mem_of_lab hu⟩
    exact cyc (nogate ht fun v h => by cases h) (nogate hu fun v h => by cases h)
      (.inl (RE.den_po ▸ hpo')) (.inr (.inl hrf))
  have hW : ∀ {e l}, H.lab e = some l → l.isW = true → H'.isW e := fun hl hw =>
    (hsame.isW_iff _).mpr ⟨_, hl, hw⟩
  have hm : ∀ {e : Eid} {l : L}, H.lab e = some l → l.loc? = some 3 → H'.loc? e = some 3 :=
    fun hl hx => (hsame.loc_eq _).trans (by simp [Graph.loc?, hl, hx])
  -- the initialisation is coherence-before each take, which follows it in program order
  have hinit : ∀ {t i : Nat}, H.lab ⟨t, i⟩ = some (.upd .acq 3 0 t) → t ≠ 0 →
      H'.co ⟨0, 1⟩ ⟨t, i⟩ := by
    intro t i ht h0
    have hl0 : H.lab ⟨0, 1⟩ = some (.wr .na 3 0) := by
      have := init_po hP ht h0 (Nat.le_refl 1)
      obtain ⟨l0, hl0⟩ := Option.isSome_iff_exists.mp (mem_of_po this).1
      rcases tid0 hP hl0 rfl with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
        first | exact hl0 | cases h
    rcases hW'.co_total _ _ (hW hl0 rfl) (hW ht rfl) ⟨3, hm hl0 rfl, hm ht rfl⟩
      (by simp; omega) with h | h
    · exact h
    · exact (cyc (nogate hl0 fun v h => by cases h) (nogate ht fun v h => by cases h)
        (.inl (RE.den_po ▸ (hpo ▸ init_po hP ht h0 (Nat.le_refl 1)))) (.inr (.inr (.inl h)))).elim
  obtain ⟨s1, l1, hr1, hr1', hl1, hx1, hv1⟩ := take_src hP hW' hrev hon ht1
  obtain ⟨s2, l2, hr2, hr2', hl2, hx2, hv2⟩ := take_src hP hW' hrev hon ht2
  have tids : ∀ {s : Eid} {l : L}, H.lab s = some l → s.tid ≠ 0 → s.tid = 1 ∨ s.tid = 2 :=
    fun hl h0 => (mev hP hl h0).1
  rcases zero_writer hP hl1 hx1 hv1 with rfl | ⟨h01, rfl, hj1, hcr1⟩ <;>
    rcases zero_writer hP hl2 hx2 hv2 with rfl | ⟨h02, rfl, hj2, hcr2⟩
  · -- both takes read the initialisation: the later one in coherence reads past the earlier
    exfalso
    have hne : (⟨1, k1 - 1⟩ : Eid) ≠ ⟨2, k2 - 1⟩ := by simp
    rcases hW'.co_total _ _ (hW ht1 rfl) (hW ht2 rfl) ⟨3, hm ht1 rfl, hm ht2 rfl⟩ hne with h | h
    · exact cyc kt2 kt1 (.inr (.inr (.inr (.inl ⟨Ne.symm hne, _, hr2', hinit ht1 (by decide)⟩))))
        (.inr (.inr (.inl h)))
    · exact cyc kt1 kt2 (.inr (.inr (.inr (.inl ⟨hne, _, hr1', hinit ht2 (by decide)⟩))))
        (.inr (.inr (.inl h)))
  · -- thread `2`'s take reads an unlock: thread `1`'s
    obtain ⟨st, sj⟩ := s2
    simp only at h02 hl2 hj2 hcr2 hr2 hr2'
    rcases tids hl2 h02 with rfl | rfl
    · exact .inl (sync_crit hP hl2 hj2 hcr2 hk1 ht1 ht2 hr2 (by omega) hc2)
    · exact (own ht2 hr2' rfl hl2 hj2 hcr2).elim
  · -- thread `1`'s take reads an unlock: thread `2`'s
    obtain ⟨st, sj⟩ := s1
    simp only at h01 hl1 hj1 hcr1 hr1 hr1'
    rcases tids hl1 h01 with rfl | rfl
    · exact (own ht1 hr1' rfl hl1 hj1 hcr1).elim
    · exact .inr (sync_crit hP hl1 hj1 hcr1 hk2 ht2 ht1 hr1 (by omega) hc1)
  · obtain ⟨st, sj⟩ := s1
    simp only at h01 hl1 hj1 hcr1 hr1 hr1'
    rcases tids hl1 h01 with rfl | rfl
    · exact (own ht1 hr1' rfl hl1 hj1 hcr1).elim
    · exact .inr (sync_crit hP hl1 hj1 hcr1 hk2 ht2 ht1 hr1 (by omega) hc1)

end Exec

/-- **The executions of the mutex program under the rule that are SC but at their failed attempts
are race-free**: within a thread, program order; thread `0`'s initialisation comes before the other
threads; two accesses of threads `1` and `2` to `m` are atomic; the two critical sections are
ordered (`crit_order`). -/
theorem mutex_free (ok : L → Prop) : ScRuleGateFree mutexRuns mgate .forbidden RC11.rs11 ok := by
  rintro H hP hW ⟨-, H', hW', hrev, hon⟩ - ⟨a, b, hne, ⟨x, hxa, hxb⟩, -, hat, hab, hba⟩
  obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp (mem_of_loc? hxa)
  obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp (mem_of_loc? hxb)
  have hxa' : la.loc? = some x := by simpa [Graph.loc?, hla] using hxa
  have hxb' : lb.loc? = some x := by simpa [Graph.loc?, hlb] using hxb
  by_cases ht : a.tid = b.tid
  · rcases sb_hb (mem_of_lab hla) (mem_of_lab hlb) ht hne with h | h
    · exact hab h
    · exact hba h
  have init_hb : ∀ {e c : Eid} {le lc : L}, H.lab e = some le → e.tid = 0 → le.loc? = some x →
      H.lab c = some lc → c.tid ≠ 0 → hb11 H e c := by
    intro e c le lc he h0 hx hc hc0
    rcases tid0 hP he h0 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact RC11.po_sub_hb _ _ _ (init_po hP hc hc0 (Nat.zero_le 1))
    · exact RC11.po_sub_hb _ _ _ (init_po hP hc hc0 (Nat.le_refl 1))
    · simp [Lab.loc?] at hx
    · simp [Lab.loc?] at hx
  by_cases ha0 : a.tid = 0
  · exact hab (init_hb hla ha0 hxa' hlb fun h => ht (ha0.trans h.symm))
  by_cases hb0 : b.tid = 0
  · exact hba (init_hb hlb hb0 hxb' hla fun h => ht (h.trans hb0.symm))
  rcases loc_cases hP hla ha0 hxa' with ⟨rfl, haa⟩ | ⟨rfl, hca, hia, hta⟩ <;>
    rcases loc_cases hP hlb hb0 hxb' with ⟨hx, hba'⟩ | ⟨hx, hcb, hib, htb⟩
  · exact hat ⟨⟨la, hla, haa⟩, ⟨lb, hlb, hba'⟩⟩
  · cases hx
  · cases hx
  · obtain ⟨at', ai⟩ := a
    obtain ⟨bt, bi⟩ := b
    simp only at ht hia hta hib htb hca hcb hla hlb hab hba
    rcases hca with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hcb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ht rfl
    · rcases crit_order hP hW' hrev hon hia hta (mem_of_lab hla) hib htb (mem_of_lab hlb) with
        h | h
      · exact hab h
      · exact hba h
    · rcases crit_order hP hW' hrev hon hib htb (mem_of_lab hlb) hia hta (mem_of_lab hla) with
        h | h
      · exact hba h
      · exact hab h
    · exact ht rfl

/-! ## The locks are built from updates -/

section Upd
variable {H : FVM.Tests.Concurrency.Model.Gr} (hP : mutexRuns H.lab)
include hP

/-- **A write of a non-zero value `t` to `m`** is thread `t`'s take. -/
theorem t_writer {w : Eid} {l : L} {t : Nat} (hl : H.lab w = some l) (hx : l.loc? = some 3)
    (hv : l.wval? = some t) (ht : t ≠ 0) : l = .upd .acq 3 0 t ∧ w.tid = t := by
  by_cases h0 : w.tid = 0
  · rcases tid0 hP hl h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [Lab.loc?, Lab.wval?]
  · obtain ⟨-, -, hm⟩ := mev hP hl h0
    rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, u, rfl⟩, -⟩ | ⟨rfl, -⟩
    · cases hv
    · simp only [Lab.wval?, Option.some.injEq] at hv; subst hv; exact ⟨rfl, rfl⟩
    · simp [Lab.loc?] at hx
    · simp [Lab.loc?] at hx
    · simp only [Lab.wval?, Option.some.injEq] at hv; exact absurd hv.symm ht

/-- **The mutex's lock word is built from updates** (`Graph.OrdUpd`) in every graph of the
program whose reads read the values of their sources: thread `0`'s initialisation comes first in
program order; the takes and unlocks are atomic updates; a take reads the initialisation (before it
in program order) or an unlock (a release, read by an acquire); an unlock reads its own take. -/
theorem mutex_ordUpd (hV : H.ValOk) (hW : H.Wf) : H.OrdUpd RC11.rs11 ordM (mgate H.lab) where
  upd e ho hg := by
    obtain ⟨x, hx, hox⟩ := ho
    have hx3 : x = 3 := by simpa [ordM] using hox
    subst hx3
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (mem_of_loc? hx)
    have hlx : l.loc? = some 3 := by simpa [Graph.loc?, hl] using hx
    rcases at_m hP hx with rfl | ⟨h0, -⟩
    · right
      have hl0 : l = .wr .na 3 0 := by
        rcases tid0 hP hl rfl with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | cases h
      subst hl0
      refine ⟨⟨_, hl, rfl⟩, fun e' hne ⟨z, h1, h2⟩ _ => ?_⟩
      rw [hx] at h1; cases h1
      rcases at_m hP h2 with rfl | ⟨h0', -⟩
      · exact absurd rfl hne
      · obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp (mem_of_loc? h2)
        exact RC11.po_sub_hb _ _ _ (init_po hP hl' h0' (Nat.le_refl 1))
    · left
      obtain ⟨-, -, hm⟩ := mev hP hl h0
      rcases hm with ⟨v, hv, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, u, rfl⟩, -⟩ | ⟨rfl, -⟩
      · exact absurd ⟨v, hv, hl⟩ hg
      · exact ⟨⟨_, hl, rfl⟩, ⟨_, hl, rfl⟩⟩
      · simp [Lab.loc?] at hlx
      · simp [Lab.loc?] at hlx
      · exact ⟨⟨_, hl, rfl⟩, ⟨_, hl, rfl⟩⟩
  rf u w ho _ hU hrf := by
    obtain ⟨lu, hlu, hU'⟩ := hU
    obtain ⟨x, hx, -⟩ := ho
    obtain ⟨-, ⟨lw, hlw, hWw⟩, hloc⟩ := hW.rf_dom u w hrf
    have hval := hV u w hrf
    rw [hlu, hlw] at hval
    simp only [Option.bind_some] at hval
    have hu0 : u.tid ≠ 0 := fun h0 => by
      rcases tid0 hP hlu h0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hU'
    have hwx : lw.loc? = some 3 ∧ x = 3 := by
      obtain ⟨-, -, hm⟩ := mev hP hlu hu0
      have hux : lu.loc? = some 3 := by
        rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, u, rfl⟩, -⟩ | ⟨rfl, -⟩ <;>
          first | rfl | cases hU'
      obtain ⟨z, h1, h2⟩ := hloc
      simp only [Graph.loc?, hlu, hlw, Option.bind_some] at h1 h2
      rw [hux] at h1; cases h1
      refine ⟨h2, ?_⟩
      simpa [Graph.loc?, hlu, hux] using hx.symm
    obtain ⟨hwl, -⟩ := hwx
    obtain ⟨ht, -, hm⟩ := mev hP hlu hu0
    rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, c, rfl⟩, -⟩ | ⟨rfl, hj, hc⟩
    · cases hU'
    · -- a take reads `0`: the initialisation, or an unlock
      have hv0 : lw.wval? = some 0 := by simpa [Lab.rval?] using hval.symm
      rcases zero_writer hP hlw hwl hv0 with rfl | ⟨-, rfl, -, -⟩
      · exact .inl (init_po hP hlu hu0 (Nat.le_refl 1))
      · exact .inr ⟨⟨_, hlw, rfl⟩, ⟨_, hlu, rfl⟩⟩
    · cases hU'
    · cases hU'
    · -- an unlock reads its thread's number: its own take
      have hvt : lw.wval? = some u.tid := by simpa [Lab.rval?] using hval.symm
      have hut : u.tid ≠ 0 := hu0
      obtain ⟨rfl, hwt⟩ := t_writer hP hlw hwl hvt hut
      obtain ⟨wt, wi⟩ := w
      obtain ⟨ut, uj⟩ := u
      simp only at hwt hlw hlu hj hc
      subst hwt
      have := unlock_take hP hlu hj hc hlw
      exact .inl (sb_po ⟨rfl, by show wi < uj; omega, mem_of_lab hlu⟩)

end Upd

/-! ## DRF-SC with locks for the program's executions -/

section Prog
variable {H : FVM.Tests.Concurrency.Model.Gr} (hP : mutexRuns H.lab)
include hP

/-- **The program is in the fragment of locks**: its synchronising events access `m`; its failed
attempts are reads of `m` that do not write. -/
theorem mutex_lockSync : H.LockSync ordM (mgate H.lab) where
  sync e l hl hs := by
    by_cases h0 : e.tid = 0
    · rcases tid0 hP hl h0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hs
    · have hm3 : H.loc? e = some 3 → H.OrdAcc ordM e := fun h => ⟨3, h, rfl⟩
      obtain ⟨-, -, hm⟩ := mev hP hl h0
      rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, u, rfl⟩, -⟩ | ⟨rfl, -⟩
      · exact .inr (hm3 (by simp [Graph.loc?, hl, Lab.loc?]))
      · exact .inr (hm3 (by simp [Graph.loc?, hl, Lab.loc?]))
      · cases hs
      · cases hs
      · exact .inr (hm3 (by simp [Graph.loc?, hl, Lab.loc?]))
  gate e he := by
    obtain ⟨v, -, hv⟩ := he
    refine ⟨⟨_, hv, rfl⟩, fun ⟨l, hl, hw⟩ => ?_, 3, ?_, rfl⟩
    · rw [hv] at hl; cases hl; cases hw
    · simp [Graph.loc?, hv, Lab.loc?]
  nap := noApartAtomics_of fun _ _ => rfl

/-- **Every racing read has an initialising write before it**, which the rule `forbidden` asks:
thread `0` writes both locations before spawning the others. -/
theorem mutex_src : ∀ r, H.RacyRead (hb11 H) r →
    ∃ w, H.isW w ∧ H.sameLoc r w ∧ hb11 H w r := by
  rintro r ⟨⟨l, hl, hR⟩, -⟩
  have h0 : r.tid ≠ 0 := fun h0 => by
    rcases tid0 hP hl h0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hR
  obtain ⟨x, -, hx, -⟩ := Lab.read_cases hR
  have hl0 := (mev hP hl h0).2.1
  -- thread `0`'s writes are before its spawns
  have hw : ∀ k, k ≤ 1 → H.mem ⟨0, k⟩ := fun k hk => (mem_iff _).mpr (by
    have := (mem_iff _).mp (mem_of_lab hl0); simp only at this ⊢; omega)
  rcases loc_cases hP hl h0 hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨l1, hl1⟩ := Option.isSome_iff_exists.mp (hw 1 (Nat.le_refl 1))
    have : l1 = .wr .na 3 0 := by
      rcases tid0 hP hl1 rfl with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | cases h
    subst this
    exact ⟨⟨0, 1⟩, ⟨_, hl1, rfl⟩,
      ⟨3, by simp [Graph.loc?, hl, hx], by simp [Graph.loc?, hl1, Lab.loc?]⟩,
      RC11.po_sub_hb _ _ _ (init_po hP hl h0 (Nat.le_refl 1))⟩
  · obtain ⟨l0, hl0'⟩ := Option.isSome_iff_exists.mp (hw 0 (Nat.zero_le 1))
    have : l0 = .wr .na 0 0 := by
      rcases tid0 hP hl0' rfl with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | cases h
    subst this
    exact ⟨⟨0, 0⟩, ⟨_, hl0', rfl⟩,
      ⟨0, by simp [Graph.loc?, hl, hx], by simp [Graph.loc?, hl0', Lab.loc?]⟩,
      RC11.po_sub_hb _ _ _ (init_po hP hl h0 (Nat.zero_le 1))⟩

omit hP in
/-- **A graph RC11 accepts under the rule reads the values of its sources**: a read with a source
does not race, so it keeps its label and source in the revaluation, which RC11 accepts. -/
theorem valOk_of_rule {ok : L → Prop}
    (hc : H.RaceValOk ((RC11.cat RC11.rs11).cons .forbidden) (hb11 H) ok) : H.ValOk := by
  obtain ⟨hnone, H', -, hrev, hc'⟩ := hc
  intro r w hrf
  have hnr : ¬ H.RacyRead (hb11 H) r := fun h => by rw [(hnone r h).1] at hrf; cases hrf
  have := hc'.1 r w (by rw [hrev.2.1 r hnr]; exact hrf)
  rwa [(SameButRval.of_revalAt hrev).bind_wval,
    (hrev.2.2 r).resolve_right fun ⟨hs, _⟩ => hnr hs] at this

/-- **DRF-SC with locks and gate reads for every execution of the mutex program under the race
rule, races of either kind counted** (`drf_sc_ruleA`, on `mutex_free`, `mutex_lockSync`,
`mutex_ordUpd`, the order from `Graph.OrdUpd.ordFree_ruleA`): an
execution RC11 accepts under the rule is race-free (failed attempts included), so no read gets the
rule's value, its lock word is ordered, RC11 accepts it, and it is SC once its failed attempts are
removed. -/
theorem mutex_drfA {ok : L → Prop} (hW : H.Wf)
    (hc : H.RaceValOk ((RC11.cat RC11.rs11).cons .forbidden) (hb11 H) ok) :
    H.RaceFreeA RC11.rs11 ∧ H.OrdFree RC11.rs11 ordM (mgate H.lab) ∧
      (∀ r, ¬ H.RacyRead (hb11 H) r) ∧ (RC11.cat RC11.rs11).cons .forbidden H ∧
      H.ScOn .forbidden (fun e => ¬ mgate H.lab e) :=
  have hsync := mutex_lockSync hP
  have r := drf_sc_ruleA (.src .forbidden) mutexRuns mgate rs11_lock rs11_rule
    (fun H' hP' hW' hc' hca _ => raceFreeA_iff.mpr
      ⟨mutex_free ok H' hP' hW' (hc'.mono fun _ h => h.1) hca,
        Graph.apartFree_of (fun _ _ => rfl) _⟩) hP hW (hc.mono fun _ h => ⟨h, trivial⟩)
    hsync.toLockModes ((mutex_ordUpd hP (valOk_of_rule hc) hW).ordFree_ruleA rs11_lock.toRsOk
      rs11_rule hW hsync.toLockModes hsync.nap.ordNap hc).atomic (.inr (mutex_src hP))
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1.1, r.2.2.2.2.1⟩

/-- **The same with data races only**: race freedom of either kind gives it. -/
theorem mutex_drf {ok : L → Prop} (hW : H.Wf)
    (hc : H.RaceValOk ((RC11.cat RC11.rs11).cons .forbidden) (hb11 H) ok) :
    H.RaceFree RC11.rs11 ∧ H.OrdFree RC11.rs11 ordM (mgate H.lab) ∧
      (∀ r, ¬ H.RacyRead (hb11 H) r) ∧ (RC11.cat RC11.rs11).cons .forbidden H ∧
      H.ScOn .forbidden (fun e => ¬ mgate H.lab e) :=
  have r := mutex_drfA hP hW hc
  ⟨r.1.raceFree, r.2⟩

end Prog

/-- **The critical section never reads the rule's value** in an execution of the mutex program that
RC11 accepts under the rule: it does not race (`mutex_drf`), so it reads from a write, and no write
of `x` writes `7`. -/
theorem crit_not_rule {H : FVM.Tests.Concurrency.Model.Gr} {ok : L → Prop} (hP : mutexRuns H.lab) (hW : H.Wf)
    (hc : H.RaceValOk ((RC11.cat RC11.rs11).cons .forbidden) (hb11 H) ok) (e : Eid) :
    H.lab e ≠ some (.rd .na 0 7) := fun he => by
  obtain ⟨-, -, -, hrc, -⟩ := mutex_drf hP hW hc
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hrc.2.1 e ⟨_, he, rfl⟩)
  have hval := hrc.1 e w hw
  obtain ⟨-, ⟨lw, hlw, hW'⟩, z, h1, h2⟩ := hW.rf_dom e w hw
  simp only [Graph.loc?, he, hlw, Option.bind_some, Lab.loc?, Option.some.injEq] at h1 h2 hval
  subst h1
  by_cases h0 : w.tid = 0
  · rcases tid0 hP hlw h0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp_all [Lab.rval?, Lab.wval?]
  · obtain ⟨-, -, hm⟩ := mev hP hlw h0
    rcases hm with ⟨v, -, rfl⟩ | ⟨rfl, -⟩ | ⟨⟨_, rfl⟩ | ⟨_, u, rfl⟩, -⟩ | ⟨rfl, -⟩ <;>
      simp_all [Lab.rval?, Lab.wval?]

/-! ## A contended execution -/

/-- thread `2` fails once to take `m`, reading thread `1`'s take, then takes it from thread `1`'s
unlock, reads `x = u` and unlocks -/
def contThr (u : Nat) : Thr :=
  [initW [0, 3] 2, [.upd .acq 3 0 1, .wr .na 0 1, .upd .rel 3 1 0],
    [.rd .acq 3 1, .upd .acq 3 0 2, .rd .na 0 u, .upd .rel 3 2 0]]
/-- the failed attempt reads the take, the take the unlock, the critical section `x := 1` -/
def contRf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 2⟩, ⟨1, 0⟩), (⟨2, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 2⟩), (⟨2, 2⟩, ⟨1, 1⟩),
    (⟨2, 3⟩, ⟨2, 1⟩)]
/-- coherence: `x` in thread order, `m` along the takes and unlocks -/
def contCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 2⟩), (⟨0, 1⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨2, 3⟩),
    (⟨1, 0⟩, ⟨1, 2⟩), (⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 0⟩, ⟨2, 3⟩), (⟨1, 2⟩, ⟨2, 1⟩), (⟨1, 2⟩, ⟨2, 3⟩),
    (⟨2, 1⟩, ⟨2, 3⟩)]
/-- the contended execution -/
abbrev contended : FVM.Tests.Concurrency.Model.Gr := mkG (contThr 1) contRf contCo

/-- **The contended runs are runs of the program.** -/
theorem contRuns (u : Nat) (rfL coL : List (Eid × Eid)) :
    mutexRuns (mkG (contThr u) rfL coL).lab := by
  have hsp : ∀ t, t = 1 ∨ t = 2 →
      (mkG (contThr u) rfL coL).lab ⟨0, t + 1⟩ = some (.spawn t) := by
    rintro t (rfl | rfl) <;> rfl
  have hg : mgate (mkG (contThr u) rfL coL).lab ⟨2, 0⟩ := ⟨1, by decide, rfl⟩
  rintro ⟨t, k⟩ l hl
  rcases t with _ | _ | _ | t <;> rcases k with _ | _ | _ | _ | k <;>
    simp [Graph.lab, mkG, contThr, initW] at hl <;> subst hl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inl rfl, hsp 1 (.inl rfl), .inr (.inl ⟨rfl, fun j hj => by
      simp at hj⟩)⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inl rfl, hsp 1 (.inl rfl), .inr (.inr (.inl
      ⟨.inl ⟨rfl, rfl⟩, by decide, rfl⟩))⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inl rfl, hsp 1 (.inl rfl), .inr (.inr (.inr
      ⟨rfl, by decide, _, .inl ⟨rfl, rfl⟩, rfl⟩))⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inr rfl, hsp 2 (.inr rfl), .inl ⟨1, by decide, rfl⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inr rfl, hsp 2 (.inr rfl), .inr (.inl ⟨rfl, fun j hj => by
      obtain rfl : j = 0 := by simp only at hj; omega
      exact hg⟩)⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inr rfl, hsp 2 (.inr rfl), .inr (.inr (.inl
      ⟨.inr ⟨rfl, u, rfl⟩, by decide, rfl⟩))⟩)))
  · exact .inr (.inr (.inr (.inr ⟨.inr rfl, hsp 2 (.inr rfl), .inr (.inr (.inr
      ⟨rfl, by decide, _, .inr ⟨rfl, u, rfl⟩, rfl⟩))⟩)))

theorem contended_wf : contended.Wf := wfB_iff.mp (by decide +kernel)
theorem contended_rc11 : rc11.cons .forbidden contended :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem contended_free : contended.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)
/-- **Thread `2` fails once**: its first event is a failed attempt, a gate read. -/
theorem contended_gate : mgate contended.lab ⟨2, 0⟩ := ⟨1, by decide, rfl⟩

/-- **DRF-SC with locks and gate reads on the contended execution**: RC11 accepts it under the
rule (it has no race, so the rule is RC11), so it is race-free, ordered, and SC once thread `2`'s
failed attempt is removed. -/
theorem contended_drf (ok : L → Prop) :
    contended.RaceFree RC11.rs11 ∧ contended.OrdFree RC11.rs11 ordM (mgate contended.lab) ∧
      contended.ScOn .forbidden (fun e => ¬ mgate contended.lab e) := by
  have hc : contended.RaceValOk ((RC11.cat RC11.rs11).cons .forbidden) (hb11 contended) ok :=
    (raceValOk_iff (Cat.readsEvents _ _) contended_wf
      (contended_free.not_racyRead_of (Graph.apartFree_of (fun _ _ => rfl) _))).mpr contended_rc11
  obtain ⟨hfree, hord, -, -, hon⟩ := mutex_drf (contRuns 1 _ _) contended_wf hc
  exact ⟨hfree, hord, hon⟩

/-- **With the critical section reading the rule's value, RC11 rejects the contended run under the
rule**, whatever its sources and coherence (`crit_not_rule`). -/
theorem contended7_not_rc11 (rfL coL : List (Eid × Eid))
    (hW : (mkG (contThr 7) rfL coL).Wf) :
    ¬ (mkG (contThr 7) rfL coL).RaceValOk ((RC11.cat RC11.rs11).cons .forbidden)
      (hb11 (mkG (contThr 7) rfL coL)) (Lab.ReadsVal 7) := fun hc =>
  crit_not_rule (contRuns 7 rfL coL) hW hc ⟨2, 2⟩ rfl

end FVM.Tests.Memory.Binding.DRF.LockRule
