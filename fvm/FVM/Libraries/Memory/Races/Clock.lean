import FVM.Libraries.Memory.Races.Hb

/-!
# Laws of the clock pass: what setting a count and a join do, and what the races keep

A clock (`VClock`) is a list of counts, one per thread, read by `VClock.get` and changed by
`VClock.set` and `VClock.join`. A proof that the pass orders two events compares their clocks
thread by thread, so it needs what each operation does to a count; a proof that two runs have the
same races compares their lists of accesses, and needs which records the races can do without:

* **Setting a count** (`VClock.get_set`) makes it the count given, raised or lowered, and changes
  no other thread's.
* **A join holds both clocks** (`VClock.le_get_join_left`, `VClock.le_get_join_right`): its count
  for each thread is at least either clock's; with the empty clock it is the clock itself
  (`VClock.join_nil`), as what a write continues is when the pass continues no release in its
  thread (`HbCfg.relThread`).
* **The pass's accesses are in position order** (`hbAccs_pairwise`).
* **Records that race with nothing can be dropped** (`hbPairs_filter`): from accesses in position
  order, as `hbAccs` gives them, dropping some that race with no access of the list keeps the
  races (`hbPairs`), pair for pair.

Threads are compared with a lawful `==` (`LawfulBEq`), as `Tid`'s is. The join's laws are
inequalities: a list may name a thread twice, `VClock.get` reads the first entry and the join
takes the greater of every entry, so a join can exceed the greater of the two counts. The pass's
own clocks name each thread once, since `VClock.set` drops the entry it replaces.
-/

namespace FVM.Memory.Races.VClock

variable {T : Type} [BEq T] [LawfulBEq T]

/-- **Setting thread `t`'s count** makes it `n`, raised or lowered, and changes no other. -/
theorem get_set (v : VClock T) (t u : T) (n : Nat) :
    (v.set t n).get u = if t == u then n else v.get u := by
  unfold VClock.set VClock.get
  by_cases h : (t == u) = true
  · simp [h]
  · have hf : (v.filter (·.1 != t)).find? (·.1 == u) = v.find? (·.1 == u) := by
      induction v with
      | nil => rfl
      | cons a v ih =>
        by_cases ha : (a.1 == t) = true
        · have hb : (a.1 != t) = false := by simp [bne, ha]
          have hau : (a.1 == u) = false := by
            have := LawfulBEq.eq_of_beq ha
            subst this
            simpa using h
          simp [hb, hau, ih]
        · have hb : (a.1 != t) = true := by simp [bne, ha]
          simp [hb, List.find?_cons, ih]
    simp [h, hf]

omit [LawfulBEq T] in
/-- **A join with the empty clock is the clock.** -/
@[simp] theorem join_nil (a : VClock T) : a.join [] = a := rfl

/-- One step of `VClock.join`, which raises `p`'s thread's count to `p`'s count. -/
private def raise (acc : VClock T) (p : T × Nat) : VClock T :=
  if acc.get p.1 < p.2 then acc.set p.1 p.2 else acc

omit [LawfulBEq T] in
private theorem join_eq (a b : VClock T) : a.join b = b.foldl raise a := by
  unfold VClock.join
  congr 1

private theorem le_get_raise (acc : VClock T) (p : T × Nat) (u : T) :
    acc.get u ≤ (raise acc p).get u := by
  unfold raise
  split
  · rename_i hlt
    rw [get_set]
    split
    · rename_i hu
      have := LawfulBEq.eq_of_beq hu
      subst this
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem le_get_raise_self (acc : VClock T) (p : T × Nat) :
    p.2 ≤ (raise acc p).get p.1 := by
  unfold raise
  split
  · simp [get_set]
  · omega

private theorem le_get_foldl (b : List (T × Nat)) (a : VClock T) (u : T) :
    a.get u ≤ (b.foldl raise a).get u := by
  induction b generalizing a with
  | nil => exact Nat.le_refl _
  | cons p b ih => exact Nat.le_trans (le_get_raise a p u) (ih _)

/-- **A join holds at least its left clock**, thread by thread. -/
theorem le_get_join_left (a b : VClock T) (u : T) : a.get u ≤ (a.join b).get u := by
  rw [join_eq]
  exact le_get_foldl b a u

/-- **A join holds at least its right clock**, thread by thread. -/
theorem le_get_join_right (a b : VClock T) (u : T) : b.get u ≤ (a.join b).get u := by
  rw [join_eq]
  induction b generalizing a with
  | nil => simp [VClock.get]
  | cons p b ih =>
    rw [List.foldl_cons]
    by_cases h : (p.1 == u) = true
    · have e : VClock.get (p :: b) u = p.2 := by simp [VClock.get, h]
      have hu := LawfulBEq.eq_of_beq h
      rw [e]
      subst hu
      exact Nat.le_trans (le_get_raise_self a p) (le_get_foldl b _ _)
    · have e : VClock.get (p :: b) u = VClock.get b u := by simp [VClock.get, h]
      rw [e]
      exact ih _

end FVM.Memory.Races.VClock

namespace FVM.Memory.Races

open FVM.Concurrency

variable {Md X V O : Type} [ModeClass Md]

/-- One event of the pass adds at most one record, at the next position, and moves the position
past it. -/
private theorem step_sorted {E : Type} (c : HbCfg X) (noSrc : Nat → X → Bool)
    (s : HbRun Md X V O) (e : Ev E (Lab Md X V O))
    (h : s.accs.Pairwise (fun a b => b.pos < a.pos) ∧ ∀ a ∈ s.accs, a.pos < s.pos) :
    (s.step c noSrc e).accs.Pairwise (fun a b => b.pos < a.pos) ∧
      ∀ a ∈ (s.step c noSrc e).accs, a.pos < (s.step c noSrc e).pos := by
  by_cases hm : ∃ l, e.2 = .mem l
  · obtain ⟨l, hl⟩ := hm
    obtain ⟨t, p⟩ := e
    simp only at hl
    subst hl
    obtain ⟨r, hacc, hrp, hpos⟩ : ∃ r : HbRec Md X V O, (s.access c noSrc t l).accs = r :: s.accs ∧
        r.pos = s.pos ∧ (s.access c noSrc t l).pos = s.pos + 1 := ⟨_, rfl, rfl, rfl⟩
    have h1 : (s.step c noSrc ((t, .mem l) : Ev E (Lab Md X V O))).accs = r :: s.accs := hacc
    have h2 : (s.step c noSrc ((t, .mem l) : Ev E (Lab Md X V O))).pos = s.pos + 1 := hpos
    rw [h1, h2]
    refine ⟨List.Pairwise.cons (fun b hb => hrp ▸ h.2 b hb) h.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := h.2 a ha
      omega
  · have he : (s.step c noSrc e).accs = s.accs ∧ (s.step c noSrc e).pos = s.pos := by
      obtain ⟨t, p⟩ := e
      cases p with
      | mem l => exact absurd ⟨l, rfl⟩ hm
      | spawn u kd => cases kd <;> exact ⟨rfl, rfl⟩
      | arrive b n kd =>
        cases kd <;> first
          | exact ⟨rfl, rfl⟩
          | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl⟩)
      | drop b n kd =>
        cases kd <;> first
          | exact ⟨rfl, rfl⟩
          | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl⟩)
      | leave b n => simp only [HbRun.step]; split <;> exact ⟨rfl, rfl⟩
      | test b n m =>
        cases m <;> first
          | exact ⟨rfl, rfl⟩
          | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl⟩)
      | rdv r e =>
        cases e with
        | meet n kd =>
          cases kd <;> first
            | exact ⟨rfl, rfl⟩
            | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl⟩)
        | gathered n => simp only [HbRun.step]; split <;> exact ⟨rfl, rfl⟩
        | _ => exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    rw [he.1, he.2]
    exact h

/-- **The pass's accesses are in position order**: `hbAccs` lists them oldest first, each at a
greater position than the one before. -/
theorem hbAccs_pairwise {E : Type} (c : HbCfg X) (noSrc : Nat → X → Bool)
    (evs : List (Ev E (Lab Md X V O))) :
    (hbAccs c noSrc evs).Pairwise (fun a b => a.pos < b.pos) := by
  have : ∀ (evs : List (Ev E (Lab Md X V O))) (s : HbRun Md X V O),
      s.accs.Pairwise (fun a b => b.pos < a.pos) ∧ (∀ a ∈ s.accs, a.pos < s.pos) →
      (evs.foldl (HbRun.step c noSrc) s).accs.Pairwise (fun a b => b.pos < a.pos) := by
    intro evs
    induction evs with
    | nil => exact fun _ h => h.1
    | cons e evs ih => exact fun s h => ih _ (step_sorted c noSrc s e h)
  exact List.pairwise_reverse.mpr (this evs {} ⟨.nil, nofun⟩)

private theorem flatMap_filter_eq {α β : Type} (l : List α) (q : α → Bool) (f : α → List β)
    (h : ∀ b ∈ l, q b = false → f b = []) : (l.filter q).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hq : q a = true
    · simp [hq, ih']
    · simp [hq, ih', h a (List.mem_cons_self ..) (by simpa using hq)]

private theorem flatMap_congr' {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ b ∈ l, f b = g b) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem takeWhile_filter {α : Type} (l : List α) (p q r : α → Bool)
    (hs : l.Pairwise (fun x y => p x = false → p y = false))
    (hrq : ∀ a ∈ l, r a = true → q a = true) :
    ((l.filter q).takeWhile p).filter r = (l.takeWhile p).filter r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    have ih' := ih hs.2 (fun b hb => hrq b (List.mem_cons_of_mem _ hb))
    have hnil : p a = false → (l.filter q).takeWhile p = [] := by
      intro hp
      cases hl : l.filter q with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ l := (List.mem_filter.mp (hl ▸ List.mem_cons_self ..)).1
        simp [hs.1 y hy hp]
    by_cases hq : q a = true
    · by_cases hp : p a = true
      · simp [List.filter_cons, hq, hp, ih']
      · simp [hq, hp]
    · have hr : r a = false := by
        cases h : r a
        · rfl
        · exact absurd (hrq a (List.mem_cons_self ..) h) hq
      by_cases hp : p a = true
      · simp [hq, hp, hr, ih']
      · simp [hq, hp, hnil (by simpa using hp)]

/-- **Records that race with nothing can be dropped**: from accesses in position order, dropping
some that race with no access of the list keeps the races, pair for pair. -/
theorem hbPairs_filter {c : HbCfg X} {as : List (HbRec Md X V O)}
    {q : HbRec Md X V O → Bool} (hs : as.Pairwise (fun a b => a.pos < b.pos))
    (hq : ∀ a ∈ as, q a = false → ∀ b ∈ as, a.races c b = false ∧ b.races c a = false) :
    hbPairs c (as.filter q) = hbPairs c as := by
  unfold hbPairs
  rw [← flatMap_filter_eq as q]
  · apply flatMap_congr'
    intro b hb
    have hb' := (List.mem_filter.mp hb).1
    congr 1
    apply takeWhile_filter
    · exact hs.imp fun {x y} hxy hx => by simp at hx ⊢; omega
    · intro a ha hr
      cases h : q a
      · rw [(hq a ha h b hb').1] at hr
        exact absurd hr (by simp)
      · rfl
  · intro b hb hqb
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro a ha
    simp [(hq b hb hqb a ((List.takeWhile_sublist _).subset ha)).2]

end FVM.Memory.Races
