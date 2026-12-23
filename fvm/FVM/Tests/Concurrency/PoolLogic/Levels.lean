import FVM.Libraries.Concurrency.PoolLogic.SyncRule

/-!
# Tests of the level rule: a level per barrier phase and per rendezvous meeting

The level rule (`BarView.LevelOk`, `RdvView.LevelOk`, and across kinds `BarCross`, `RdvCross`) at
the views a thread has at each arrival of a sequence that alternates between objects. Levels belong
to phases and meetings, so they rise along the thread's order and every arrival passes the rule.
Under one level per barrier and per rendezvous, each pair of arrivals below contradicted the rule
whatever the levels.

* **A meeting before each phase**, twice: meeting `0`, phase `0`, meeting `1`, phase `1`
  (`meeting_before_each_phase`); and in a loop of `N` rounds (`alternate_loop`).
* **A meeting, a phase, a meeting** (`meeting_phase_meeting`).
* **Two rendezvous in turn**: meeting `0` of the first, meeting `0` of the second, meeting `1` of
  the first (`two_rdv_alternate`).
* **A phase, then a lone meeting of the rendezvous met before it** (`phase_then_lone_meeting`).

And the strict rendezvous's lists: a later list inside the earlier, the same thread meeting with
its group, then alone (`groupThenAlone`), or a group then a sub-group (`groupThenSub`), is a strict
protocol (`RdvProtocol.uniform`). The whole logic at an alternating loop is proved in
`FVM.Tests.Concurrency.PoolLogic.SyncLoop`.
-/

namespace FVM.Tests.Concurrency.PoolLogic.Levels

open FVM FVM.Concurrency FVM.Memory MProp

/-- A rendezvous view over the toy's resources. -/
abbrev RW := RdvView Nat (Nat × Nat) Nat Nat

/-- A barrier view over the toy's resources. -/
abbrev BW := BarView Nat (Nat × Nat) Nat Nat

/-- A thread's view at the combined component, with unit indices. -/
abbrev SV := SyncV Unit Nat (Nat × Nat) Nat Nat

/-! ## Protocols and views -/

/-- **A strict rendezvous of one member `i`**, `m` meetings each listing it, meeting `j` at level
`2 * j`: levels rising along the member's meetings. Nothing handed in or taken out. -/
def rp (i : Tid) (m : Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [i]
  meetings := m
  level j := 2 * j
  strict := true
  exitOrd := false
  key _ := []
  mem _ := [i]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by simp
  mem_nodup _ _ := by simp
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ h _ _ _ := Nat.mul_le_mul_left 2 h
  rule _ _ _ _ h := h

/-- The same rendezvous at odd levels, `2 * j + 1`: the second of two rendezvous met in turn. -/
def rp' (i : Tid) (m : Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat :=
  { rp i m with
    level := fun j => 2 * j + 1
    level_mono := fun _ _ _ h _ _ _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1 }

/-- **A barrier of one slot**, `m` phases, phase `n` at level `2 * n + 1`: between the meetings `n`
and `n + 1` of `rp`. -/
def bp (m : Nat) : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := m
  level n := 2 * n + 1
  strict := true
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- The barrier view holding slot `0` of `b` at phase `n`. -/
def bv (b : Tid) (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n : Nat) : BW :=
  fun b' s => if b' = b ∧ s = 0 then some (π, n) else none

/-- The rendezvous view holding slot `i` of `r` at position `p`. -/
def rv (r i : Tid) (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (p : Nat) : RW :=
  fun r' t => if r' = r ∧ t = i then some (π, p) else none

/-- The rendezvous view holding slot `i` of `r₁` at `p₁` and of `r₂` at `p₂`. -/
def rv2 (r₁ r₂ i : Tid) (π₁ π₂ : RdvProtocol Nat (Nat × Nat) Nat Nat) (p₁ p₂ : Nat) : RW :=
  fun r' t => if t = i then (if r' = r₁ then some (π₁, p₁) else if r' = r₂ then some (π₂, p₂)
    else none) else none

/-- The combined view: barrier `b`'s slot `0` at phase `n` of `bp m`, slot `i` of `r` at position
`p` of `rp i m'`. -/
def sv (b r i : Tid) (m n m' p : Nat) : SV :=
  (Perms.empty, bv b (bp m) n, rv r i (rp i m') p, 0)

/-- **A slot is above the levels below its next meeting** (`RdvProtocol.above_of_next`), and stays
above them as it moves on (`RdvProtocol.above_mono`): slot `i` of `rp` at position `p`, its next
meeting `p` at level `2 * p`. -/
theorem rp_above (i : Tid) (m p lv : Nat) (h : lv < 2 * p) :
    (rp i m).above i p lv ∧ (rp i m).above i (p + 1) lv :=
  have h₀ : (rp i m).above i p lv :=
    (rp i m).above_of_next (j₀ := p) (by simp [rp]) (fun _ h₁ h₂ => absurd h₂ (Nat.not_lt.2 h₁)) h
  ⟨h₀, (rp i m).above_mono (Nat.le_succ p) h₀⟩

/-! ## The level rule at each arrival -/

/-- **At a meeting `j` with the barrier's slot at phase `j`**: the barrier's next phase is above
the meeting (`2 * j < 2 * j + 1`), and the thread holds no other rendezvous slot. -/
theorem meet_ok (b r i : Tid) (m m' j : Nat) (hj : j < m') (hjm : j ≤ m) :
    RdvCross (sv b r i m j m' j) r i ∧
      (sv b r i m j m' j).2.2.1.LevelOk r i ((rp i m').level j) := by
  refine ⟨?_, ?_⟩
  · intro π p j' hv hp hj' _ hskip b' s π' n hb hn
    simp only [sv, rv, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [sv, bv] at hb
    split at hb
    · cases hb
      -- the arrival is at meeting `j` itself, the first listing `i`
      have : j' = j := by
        rcases Nat.lt_or_ge j j' with hlt | hge
        · exact absurd (by simp [rp]) (hskip j (Nat.le_refl _) hlt)
        · omega
      subst this
      rw [BarProtocol.nextAt_of_lt (show j' < (bp m).phases + 2 by show j' < m + 2; omega)]
      simp [rp, bp]
    · cases hb
  · intro r' t' π' p' hne hv
    simp only [sv, rv] at hv
    split at hv
    · rename_i h; exact absurd ⟨h.1, h.2⟩ hne
    · cases hv

/-- **At phase `n` with the rendezvous's slot at position `n + 1`**: every meeting ahead of it is
above the phase (`2 * n + 1 < 2 * j` for `j ≥ n + 1`), and the thread holds no other barrier
slot. -/
theorem arrive_ok (b r i : Tid) (m m' n : Nat) :
    BarCross (sv b r i m n m' (n + 1)) b ∧
      (sv b r i m n m' (n + 1)).2.1.LevelOk b 0 ((bp m).level n) := by
  refine ⟨?_, ?_⟩
  · intro sl π n' hb _ r' t π' p hr j hpj _ _
    simp only [sv, bv] at hb
    split at hb
    · cases hb
      simp only [sv, rv] at hr
      split at hr
      · cases hr; simp only [rp, bp]; omega
      · cases hr
    · cases hb
  · intro b' s' π' n' hne hb
    simp only [sv, bv] at hb
    split at hb
    · rename_i h; exact absurd ⟨h.1, h.2⟩ hne
    · cases hb

/-- **A meeting before each phase, twice** (meeting `0`, phase `0`, meeting `1`, phase `1`): the
level rule holds at each of the four arrivals. Under one level per object, the arrival at phase `0`
(the rendezvous's slot with a meeting ahead) and the one at meeting `1` (the barrier's slot with a
phase ahead) asked opposite orders. -/
theorem meeting_before_each_phase (b r i : Tid) :
    RdvCross (sv b r i 2 0 2 0) r i ∧ BarCross (sv b r i 2 0 2 1) b ∧
      RdvCross (sv b r i 2 1 2 1) r i ∧ BarCross (sv b r i 2 1 2 2) b :=
  ⟨(meet_ok b r i 2 2 0 (by omega) (by omega)).1, (arrive_ok b r i 2 2 0).1,
    (meet_ok b r i 2 2 1 (by omega) (by omega)).1, (arrive_ok b r i 2 2 1).1⟩

/-- **A meeting, a phase, a meeting**, with a phase after: the level rule holds at the three
arrivals. -/
theorem meeting_phase_meeting (b r i : Tid) :
    RdvCross (sv b r i 2 0 2 0) r i ∧ BarCross (sv b r i 2 0 2 1) b ∧
      RdvCross (sv b r i 2 1 2 1) r i :=
  ⟨(meet_ok b r i 2 2 0 (by omega) (by omega)).1, (arrive_ok b r i 2 2 0).1,
    (meet_ok b r i 2 2 1 (by omega) (by omega)).1⟩

/-- **A loop of `N` rounds**, each a meeting then a phase: at round `j`, the level rule holds at
the meeting and at the phase, every round alike. -/
theorem alternate_loop (b r i : Tid) (N j : Nat) (hj : j < N) :
    (RdvCross (sv b r i N j N j) r i ∧
      (sv b r i N j N j).2.2.1.LevelOk r i ((rp i N).level j)) ∧
    (BarCross (sv b r i N j N (j + 1)) b ∧
      (sv b r i N j N (j + 1)).2.1.LevelOk b 0 ((bp N).level j)) :=
  ⟨meet_ok b r i N N j hj (by omega), arrive_ok b r i N N j⟩

/-- **A phase, then a lone meeting of the rendezvous met before it** (meeting `0`, phase `0`,
meeting `1`, the barrier's phases over): the level rule holds at the phase, the rendezvous's
slot having its lone meeting ahead, and at the first meeting, the barrier's phase ahead. -/
theorem phase_then_lone_meeting (b r i : Tid) :
    BarCross (sv b r i 1 0 2 1) b ∧ RdvCross (sv b r i 1 0 2 0) r i :=
  ⟨(arrive_ok b r i 1 2 0).1, (meet_ok b r i 1 2 0 (by omega) (by omega)).1⟩

/-- **Two rendezvous in turn** (meeting `0` of `rA`, at level `0`; meeting `0` of `rB`, at `1`;
meeting `1` of `rA`, at `2`): the level rule holds at the three arrivals, each other slot being
above the meeting. Under one level per rendezvous, the first two contradicted each other. -/
theorem two_rdv_alternate (rA rB i : Tid) (hne : rA ≠ rB) :
    (rv2 rA rB i (rp i 2) (rp' i 1) 0 0).LevelOk rA i ((rp i 2).level 0) ∧
      (rv2 rA rB i (rp i 2) (rp' i 1) 1 0).LevelOk rB i ((rp' i 1).level 0) ∧
      (rv2 rA rB i (rp i 2) (rp' i 1) 1 1).LevelOk rA i ((rp i 2).level 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro r' t' π' p' hn hv j hpj hj ht
    simp only [rv2] at hv
    split at hv
    · rename_i hti
      subst hti
      split at hv
      · rename_i hr; subst hr
        first
        | exact absurd ⟨rfl, rfl⟩ hn
        | (cases hv; simp only [rp, rp'] at hj ⊢; omega)
      · split at hv
        · rename_i _ hr; subst hr
          first
          | exact absurd ⟨rfl, rfl⟩ hn
          | (cases hv; simp only [rp, rp'] at hj ⊢; omega)
        · cases hv
    · cases hv

/-! ## Nested lists at a strict rendezvous -/

/-- **A group meets, then one of its members alone**, at a strict rendezvous: meeting `0` lists
`t` and `u`, meeting `1` lists `t` alone, inside the earlier list. -/
def groupThenAlone (t u : Tid) (htu : t ≠ u) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [t, u]
  meetings := 2
  level j := j
  strict := true
  exitOrd := false
  key _ := []
  mem j := if j = 0 then [t, u] else [t]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by simp [htu]
  mem_nodup j _ := by by_cases h : j = 0 <;> simp [h, htu]
  mem_slots j _ x hx := by by_cases h : j = 0 <;> simp_all
  uniform _ j j' hjj' _ _ x hx := by
    have : j = 0 := by omega
    subst this
    have : j' ≠ 0 := by omega
    simp only [this, ite_false, List.mem_singleton] at hx
    simp [hx]
  level_mono _ _ _ h _ _ _ := h
  rule _ _ _ _ h := h

/-- **A group meets, then a sub-group**, at a strict rendezvous: meeting `0` lists `t`, `u`, `w`,
meeting `1` lists `t` and `u`, inside the earlier list. -/
def groupThenSub (t u w : Tid) (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w) :
    RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [t, u, w]
  meetings := 2
  level j := j
  strict := true
  exitOrd := false
  key _ := []
  mem j := if j = 0 then [t, u, w] else [t, u]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by simp [htu, htw, huw]
  mem_nodup j _ := by by_cases h : j = 0 <;> simp [h, htu, htw, huw]
  mem_slots j _ x hx := by
    by_cases h : j = 0
    · simpa [h] using hx
    · simp only [h, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx <;> simp [hx]
  uniform _ j j' hjj' _ _ x hx := by
    have : j = 0 := by omega
    subst this
    have : j' ≠ 0 := by omega
    simp only [this, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  level_mono _ _ _ h _ _ _ := h
  rule _ _ _ _ h := h

/-- The two meetings of `groupThenAlone` share a thread and differ: a strict protocol the old
`uniform` (overlapping lists equal) refused. -/
example : Rdv.overlaps ((groupThenAlone (Tid.root.child 1) (Tid.root.child 2) (by decide)).mem 0)
    ((groupThenAlone (Tid.root.child 1) (Tid.root.child 2) (by decide)).mem 1) = true ∧
    (groupThenAlone (Tid.root.child 1) (Tid.root.child 2) (by decide)).mem 0 ≠
      (groupThenAlone (Tid.root.child 1) (Tid.root.child 2) (by decide)).mem 1 := by
  refine ⟨by decide, ?_⟩
  simp [groupThenAlone]

end FVM.Tests.Concurrency.PoolLogic.Levels
