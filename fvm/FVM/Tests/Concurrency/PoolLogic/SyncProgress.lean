import FVM.Libraries.Concurrency.PoolLogic.SyncRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule.Progress`: threads that spin on a phase

A thread that arrived at a barrier without waiting and tests the phase until it completes spins
(`SpinsAt`). The tests check, at a pool agreeing with the ghost states:

- a slot pending at a phase that has not completed is pending at the open phase, before the last
  and not full, so its holder, waiting for nothing and keeping the level rule, spins there;
- **a gated observer that tests spins** (`SpinsAt.of_obs`): a thread holding only an observer right
  that carries a phase, at a phase that has not completed, spins there, waiting for nothing; with
  one other thread, that thread can move and does not spin;
- **two threads, a barrier, one spinning**: thread `a` spins at the open phase of barrier `b`,
  holding its slot pending; then not every thread that can move spins (`sync_progress`), and some
  thread that can move does not spin (`exists_live_not_spinning`): with `a` and one other thread
  `c`, it is `c`;
- the negative case, the livelock the level rule excludes: two threads, each spinning at a phase
  of one barrier while it holds the other barrier's slot idle at its phase, each waiting for the
  other's arrival; under a fair schedule both spin forever. Their level rules ask each phase to be
  of a lower level than the other, which no levels meet;
- a pool where every thread that can move spins has no thread ready to move
  (`sync_progress_ready`), so, with no thread waiting on a condition, a pool with a thread ready to
  move has one ready to move that does not spin (`exists_ready_not_spinning`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncProgress

open FVM FVM.Concurrency

variable {σ μ E C R Blk Loc Cell Info : Type}
  {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}

/-- **A pending slot's holder spins at the open phase**: a slot of `b` pending at phase `n`, which
has not completed, is at the barrier's open phase, before the last and not full; a holder that
waits for nothing and keeps the level rule spins there. -/
example (hb : BarsOk bg k) {a b : Tid} {s n : Nat} {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    (hbp : bg.protocol b = some π) (ho : k.bar? b = some o)
    (hs : bg.slot b s = some (.pend a n)) (hn : ¬ n < o.phase)
    (hw : k.barWait a = none) (hr : k.rdvWait a = none)
    (hidle : ∀ b' s' n', bg.slot b' s' = some (.idle a n') → False)
    (hpend : ∀ b' s' n', bg.slot b' s' = some (.pend a n') → b' = b ∧ n' = n)
    (hrdv : ∀ r t' p, rg.slot r t' = some (.idle a p) → False) :
    SpinsAt bg rg k a b n where
  noPhase := hw
  noMeet := hr
  isOpen := ⟨π, o, hbp, ho, hb.pend_open hbp ho hs hn⟩
  level _ b' s' n' _ _ hs' _ _ _ := (hidle b' s' n' hs').elim
  level_pend _ b' s' n' _ _ hs' hne _ _ := (hne (hpend b' s' n' hs')).elim
  cross _ r t' p _ _ hs' _ := (hrdv r t' p hs').elim
  holds := ⟨π, hbp, .inl ⟨s, hs⟩⟩

/-- **A gated observer that tests spins**: thread `a` holds only observer right `c` of barrier `b`,
at phase `n`, before the last, which has not completed, and no rendezvous slot; waiting for nothing,
it spins at `n`: its level rule at the right holds, as it holds nothing else. -/
example (hb : BarsOk bg k) {a b : Tid} {c n : Nat} {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    (ho : k.bar? b = some o) (hn : ¬ n < o.phase)
    (hv : bg.view a b (π.oIdx c) = some (π, n)) (hc : c < π.observers) (hnp : n < π.phases)
    (honly : ∀ b' s' y, bg.view a b' s' = some y → b' = b ∧ s' = π.oIdx c)
    (hw : k.barWait a = none) (hr : k.rdvWait a = none)
    (hrdv : ∀ r t' p, rg.slot r t' = some (.idle a p) → False) :
    SpinsAt bg rg k a b n :=
  SpinsAt.of_obs hb ho hn hv hc hnp (fun b' s' _ _ hne hv' _ => absurd (honly b' s' _ hv') hne)
    hw hr (fun r t' p _ hs _ => (hrdv r t' p hs).elim)

/-- **The helper of a gated observer**: with `a` spinning as above and able to move, and `c` the only
other thread, `c` can move and does not spin. -/
example (hb : BarsOk bg k) (hm : MeetsOk rg k) (hcr : CrossOk bg rg) {a c b : Tid} {d n : Nat}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} {tha : Thr σ μ E C R}
    (hga : k.get a = some tha) (hla : k.live tha.status = true)
    (ho : k.bar? b = some o) (hn : ¬ n < o.phase)
    (hv : bg.view a b (π.oIdx d) = some (π, n)) (hd : d < π.observers) (hnp : n < π.phases)
    (hl : (bg.view a).LevelOk b (π.oIdx d) (π.level n))
    (hw : k.barWait a = none) (hr : k.rdvWait a = none)
    (hrdv : ∀ r t' p, rg.slot r t' = some (.idle a p) → False)
    (honly : ∀ u th, k.get u = some th → u = a ∨ u = c) :
    ∃ th, k.get c = some th ∧ k.live th.status = true ∧ ∀ b n, ¬ SpinsAt bg rg k c b n := by
  have hs : SpinsAt bg rg k a b n :=
    SpinsAt.of_obs hb ho hn hv hd hnp hl hw hr (fun r t' p _ h _ => (hrdv r t' p h).elim)
  obtain ⟨u, th, hth, hlu, hns⟩ := exists_live_not_spinning hb hm hcr ⟨a, tha, hga, hla⟩
  rcases honly u th hth with rfl | rfl
  · exact absurd hs (hns b n)
  · exact ⟨th, hth, hlu, hns⟩

/-- **Two threads, a barrier, one spinning**: if thread `a` spins at a phase of barrier `b`, not
every thread that can move spins. -/
example (hb : BarsOk bg k) (hm : MeetsOk rg k) (hc : CrossOk bg rg) {a b : Tid} {n : Nat}
    (hs : SpinsAt bg rg k a b n) :
    ¬ ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n :=
  fun hall => (sync_progress hb hm hc hall).1 a b n hs

/-- **The helper**: with `a` spinning at the open phase of `b` and able to move, some thread can
move and does not spin. If the only other thread is `c`, which holds `b`'s other slot, it is
`c`. -/
example (hb : BarsOk bg k) (hm : MeetsOk rg k) (hc : CrossOk bg rg) {a c b : Tid} {n : Nat}
    {tha : Thr σ μ E C R} (hga : k.get a = some tha) (hla : k.live tha.status = true)
    (hs : SpinsAt bg rg k a b n) (honly : ∀ u th, k.get u = some th → u = a ∨ u = c) :
    ∃ th, k.get c = some th ∧ k.live th.status = true ∧ ∀ b n, ¬ SpinsAt bg rg k c b n := by
  obtain ⟨u, th, hth, hl, hns⟩ := exists_live_not_spinning hb hm hc ⟨a, tha, hga, hla⟩
  rcases honly u th hth with rfl | rfl
  · exact absurd hs (hns b n)
  · exact ⟨th, hth, hl, hns⟩

/-- **The livelock the level rule excludes**: thread `a` spins at phase `0` of `b₁` holding `b₂`'s
slot idle at phase `0`, and thread `c` spins at phase `0` of `b₂` holding `b₁`'s slot idle at phase
`0`: each waits for the other's arrival, and both spin forever. The two level rules ask
`π₁.level 0 < π₂.level 0` and the converse. -/
example {a c b₁ b₂ : Tid} {s₁ s₂ : Nat} {π₁ π₂ : BarProtocol Blk Loc Cell Info} (hne : b₁ ≠ b₂)
    (h₁ : bg.protocol b₁ = some π₁) (h₂ : bg.protocol b₂ = some π₂)
    (hp₁ : 0 < π₁.phases) (hp₂ : 0 < π₂.phases)
    (ha : bg.slot b₂ s₂ = some (.idle a 0)) (hc : bg.slot b₁ s₁ = some (.idle c 0)) :
    ¬ (SpinsAt bg rg k a b₁ 0 ∧ SpinsAt bg rg k c b₂ 0) := fun ⟨sa, sc⟩ => by
  have h₁₂ := sa.level π₁ b₂ s₂ 0 π₂ h₁ ha (fun ⟨e, _⟩ => hne e.symm) h₂ hp₂
  have h₂₁ := sc.level π₂ b₁ s₁ 0 π₁ h₂ hc (fun ⟨e, _⟩ => hne e) h₁ hp₁
  omega

/-- **No thread ready to move** where every thread that can move spins. -/
example (hb : BarsOk bg k) (hm : MeetsOk rg k) (hc : CrossOk bg rg)
    (hall : ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n) :
    k.readyList = [] :=
  sync_progress_ready hb hm hc hall

/-- **The helper, ready to move**: with no thread waiting on a condition, a pool with a thread
ready to move has one ready to move that does not spin. -/
example (hb : BarsOk bg k) (hm : MeetsOk rg k) (hc : CrossOk bg rg)
    (hcond : ∀ u th q c, k.get u = some th → th.status ≠ .blocked (.cond q c))
    (hr : k.readyList ≠ []) : ∃ u, u ∈ k.readyList ∧ ∀ b n, ¬ SpinsAt bg rg k u b n :=
  exists_ready_not_spinning hb hm hc hcond hr

end FVM.Tests.Concurrency.PoolLogic.SyncProgress
