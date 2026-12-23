import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Pool
import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Moves

/-!
# Barriers and rendezvous in one program: the requests' moves and no stuck pool

A pool agreeing with the combined component is not stuck while a thread waits at a phase or a
meeting that has not completed (`sync_no_stuck`): by strong induction on the level, each kind's
one-level step (`BarsOk.no_stuck_level`, `MeetsOk.no_stuck_level`), a holder waiting at the other
kind being at a lower level by the level rule across kinds (`CrossOk`). The answers to the barrier
requests are the phase rule's and those to the rendezvous requests the meeting rule's, at the
views' other parts, the other kind's ghost state unchanged but for the barrier entries a meeting
carries (`syncGhost_bar_step`): an arrival at a meeting hands its entries in (`BarGhost.mhandIn`),
the arrival that completes the meeting hands out the shares (`BarGhost.reassign`), and a leave
reveals the leaver's share (`BarGhost.mreveal`), what meetings carry agreeing throughout
(`MeetCarryOk`); no request faults from its assertion (`syncGhost_bar_fault`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

variable {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}
  {jn : Tid → Tid → Prop}

/-- **No stuck pool at a phase or a meeting**, level by level. Provisional: the parameter `jn` and
the premise `hjn` (CONTRIBUTING, "Stability tiers"); the default needs neither. -/
theorem sync_no_stuck {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn) (hc : CrossOk bg rg)
    (hstuck : k.stuck = true) (L : Nat) (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    (∀ b π o t n c th, bg.protocol b = some π → π.level n = L → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False) ∧
    (∀ r π t j v, rg.protocol r = some π → π.level j = L → rg.slot r t = some (.wait j v) →
      rg.fin r j = false → False) := by
  have hlive := (Cfg.stuck_iff k).1 hstuck
  induction L using Nat.strongRecOn with
  | ind L ih =>
  -- the rendezvous part at level `L`: a holder waiting at a phase is at a lower barrier level
  have hrdv : ∀ r π t j v, rg.protocol r = some π → π.level j = L →
      rg.slot r t = some (.wait j v) → rg.fin r j = false → False :=
    hm.no_stuck_level hstuck L
      (fun r π t j v hr hlt hs hf => (ih (π.level j) hlt).2 r π t j v hr rfl hs hf)
      (by
        intro u th b m c r t p π j hth hst e hr hpj hj ht hL
        obtain ⟨s, hs⟩ := hb.waits u b m (by rw [Cfg.barWait_of_get hth, hst]; rfl)
        obtain ⟨π', hb'⟩ := Option.isSome_iff_exists.1 (hb.slot_protocol b s _ hs)
        obtain ⟨o', ho', -⟩ := hb.object b π' hb'
        have hlv := hc.bar b s u m π' r t p π hs hb' e hr j hpj hj ht
        have hl := hlive u th hth
        have hm' : ¬ m < o'.phase := by rw [hst] at hl; simpa [Cfg.live, ho'] using hl
        exact (ih (π'.level m) (by omega)).1 b π' o' u m c th hb' rfl ho' hth hst hm')
      (hjn := hjn)
  refine ⟨hb.no_stuck_level hstuck L
    (fun b π o t n c th hb' hlt => (ih (π.level n) hlt).1 b π o t n c th hb' rfl) ?_
    (hjn := hjn), hrdv⟩
  -- a holder of a barrier slot of level `L` waiting at a meeting is at a lower rendezvous level
  intro u th r n w f b s m π hth hst e hbp hm' hL
  have hw : k.rdvWait u = some (r, n, w) := by simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
  obtain ⟨j, hs, hn⟩ := hm.waits u r n w hw
  obtain ⟨π', hr'⟩ := Option.isSome_iff_exists.1 (hm.slot_protocol r u _ hs)
  obtain ⟨o', ho', hok'⟩ := hm.object r π' hr'
  have hlv : π'.level j < π.level m := by
    rcases e with e | ⟨m', e, hm₁⟩
    · exact hc.rdv r u j w π' b s m π hs hr' e hbp hm'
    · have := hc.rdv_pend r u j w π' b s m' π hs hr' e hbp (by omega)
      rw [hm₁] at this; exact this
  cases hf : rg.fin r j with
  | false => exact (ih (π'.level j) (by omega)).2 r π' u j w hr' rfl hs hf
  | true =>
    have hl := hlive u th hth
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hok'.result_isSome hn hf)
    rw [hst] at hl; simp [Cfg.live, ho', hg] at hl

/-! ## Helpers: the other kind's agreement and the level rule across kinds after a move -/

/-- A thread waits for at most one of a phase and a meeting. -/
private theorem wait_excl {k : Cfg σ μ E C R} {t : Tid} {x : Tid × Nat} {y : Tid × Nat × List Nat}
    (hb : k.barWait t = some x) (hr : k.rdvWait t = some y) : False := by
  unfold Cfg.barWait at hb
  unfold Cfg.rdvWait at hr
  cases hg : k.get t with
  | none => rw [hg] at hb; cases hb
  | some th =>
    rw [hg] at hb hr
    simp only [Option.bind_some] at hb hr
    unfold Status.barWait at hb
    split at hb
    · rename_i b n c hs
      rw [hs] at hr; simp [Status.rdvWait] at hr
    · cases hb

private theorem rview_of {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {π : RdvProtocol Blk Loc Cell Info} {sg : RSlot} (hp : rg.protocol r = some π)
    (hs : rg.slot r t = some sg) :
    rg.view u r t = if sg.who t = u then some (π, sg.pos) else none := by
  simp only [RdvGhost.view, hp, hs]

private theorem rview_eq_some {rg : RdvGhost Blk Loc Cell Info} {u r t : Tid}
    {y : RdvProtocol Blk Loc Cell Info × Nat} (h : rg.view u r t = some y) :
    ∃ π sg, rg.protocol r = some π ∧ rg.slot r t = some sg ∧ sg.who t = u ∧ y = (π, sg.pos) := by
  cases hp : rg.protocol r with
  | none => simp [RdvGhost.view, hp] at h
  | some π =>
    cases hs : rg.slot r t with
    | none => simp [RdvGhost.view, hp, hs] at h
    | some sg =>
      rw [rview_of hp hs] at h
      split at h
      · rename_i hw; cases h; exact ⟨π, sg, rfl, rfl, hw, rfl⟩
      · cases h

private theorem sep_assoc_l {P Q S : MProp Blk Loc Cell Info} {a : Res Blk Loc Cell Info}
    (h : (P ∗ (Q ∗ S)) a) : ((P ∗ Q) ∗ S) a := by
  rw [sep_assoc]; exact h

private theorem sep_assoc_r {P Q S : MProp Blk Loc Cell Info} {a : Res Blk Loc Cell Info}
    (h : ((P ∗ Q) ∗ S) a) : (P ∗ (Q ∗ S)) a := by
  rw [← sep_assoc]; exact h

private theorem sep_swap_in {P Q S : MProp Blk Loc Cell Info} {a : Res Blk Loc Cell Info}
    (h : (P ∗ (Q ∗ S)) a) : ((P ∗ S) ∗ Q) a := by
  rw [sep_comm Q S, ← sep_assoc] at h; exact h

private theorem sep_swap_out {P Q S : MProp Blk Loc Cell Info} {a : Res Blk Loc Cell Info}
    (h : ((P ∗ S) ∗ Q) a) : (P ∗ (Q ∗ S)) a := by
  rw [sep_comm Q S, ← sep_assoc]; exact h

/-- An answered request leaves the other threads' entries, and does not lower a count of
creations. -/
private theorem barMove_ok_get {k k' : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} (hth : k.get i = some th)
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) (hth' : k'.get i = some th') :
    (∀ t, t ≠ i → k'.get t = k.get t) ∧ ∀ t, k.kidsOf t ≤ k'.kidsOf t := by
  obtain ⟨pe, st, -, -, -, h2⟩ := Cfg.barMove_ok hb
  have hid := Cfg.get_id hth
  rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
  · have hne : ∀ t, t ≠ i → k'.get t = k.get t := fun t ht => by
      rw [Cfg.get_of_thr h2,
        Cfg.get_upd_ne _ (show ({ th with status := st } : Thr σ μ E C R).id = i from hid) ht]
    refine ⟨hne, fun t => ?_⟩
    by_cases ht : t = i
    · subst ht
      unfold Cfg.kidsOf
      rw [hth, hth']
      rw [Cfg.get_of_thr h2, Cfg.get_upd_status hth st, ite_eq_left rfl] at hth'
      cases hth'; simp
    · unfold Cfg.kidsOf; rw [hne t ht]; exact Nat.le_refl _
  · have hne : ∀ t, t ≠ i → k'.get t = k.get t := fun t ht => by
      rw [Cfg.get_of_thr h2, Cfg.get_upd_ne _
        (show ({ th with kids := th.kids + 1, status := st } : Thr σ μ E C R).id = i from hid) ht]
    refine ⟨hne, fun t => ?_⟩
    by_cases ht : t = i
    · subst ht
      unfold Cfg.kidsOf
      rw [hth, hth']
      rw [Cfg.get_of_thr h2,
        Cfg.get_upd_of (th' := { th with kids := th.kids + 1, status := st }) hth rfl,
        ite_eq_left rfl] at hth'
      cases hth'; simp
    · unfold Cfg.kidsOf; rw [hne t ht]; exact Nat.le_refl _

/-- The counts agree after a move that changes only thread `i`'s entry. -/
private theorem kidsOk_of {kd kd' : Tid → Nat} {k k' : Cfg σ μ E C R} {i : Tid}
    {th' : Thr σ μ E C R} (hko : KidsOk kd k) (hth' : k'.get i = some th')
    (hne : ∀ t, t ≠ i → k'.get t = k.get t) (hi : kd' i = th'.kids)
    (hkd : ∀ t, t ≠ i → kd' t = kd t) : KidsOk kd' k' := by
  intro t th₁ ht
  by_cases hti : t = i
  · subst hti; rw [hth'] at ht; cases ht; exact hi
  · rw [hne t hti] at ht; rw [hkd t hti]; exact hko t th₁ ht

/-- A thread waiting for no phase after a move holds no waiting barrier slot. -/
private theorem noWait_bar {bg' : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info}
    {k' : Cfg σ μ E C R} {i : Tid} {th' : Thr σ μ E C R} (hbo' : BarsOk bg' k' jn)
    (hth' : k'.get i = some th') (hw : th'.status.barWait = none) :
    ∀ b s n (π : BarProtocol Blk Loc Cell Info), bg'.slot b s = some (.wait i n) →
      bg'.protocol b = some π → ∀ r t p (π' : RdvProtocol Blk Loc Cell Info),
        rg.slot r t = some (.idle i p) → rg.protocol r = some π' →
          π'.above t p (π.level n) := fun b s n _ hs _ _ _ _ _ _ _ => by
  have h1 := hbo'.slot_waits b s i n hs
  rw [Cfg.barWait_of_get hth', hw] at h1; cases h1

/-- A thread waiting for no meeting after a move holds no waiting rendezvous slot. -/
private theorem noWait_rdv {bg : BarGhost Blk Loc Cell Info} {rg' : RdvGhost Blk Loc Cell Info}
    {k' : Cfg σ μ E C R} {i : Tid} {th' : Thr σ μ E C R} (hmo' : MeetsOk rg' k' jn)
    (hth' : k'.get i = some th') (hw : th'.status.rdvWait = none) :
    ∀ r j v (π : RdvProtocol Blk Loc Cell Info), rg'.slot r i = some (.wait j v) →
      rg'.protocol r = some π → ∀ b s n (π' : BarProtocol Blk Loc Cell Info),
        bg.slot b s = some (.idle i n) → bg.protocol b = some π' → n < π'.phases →
          π.level j < π'.level n := fun r j v _ hs _ _ _ _ _ _ _ _ => by
  obtain ⟨m, -, h1⟩ := hmo'.slot_waits r i j v hs
  unfold Cfg.rdvWait at h1; rw [hth'] at h1; simp [hw] at h1

/-- A thread waiting for no meeting after a move holds no waiting rendezvous slot (its pending
barrier slots). -/
private theorem noWait_rdv_pend {bg : BarGhost Blk Loc Cell Info}
    {rg' : RdvGhost Blk Loc Cell Info} {k' : Cfg σ μ E C R} {i : Tid} {th' : Thr σ μ E C R}
    (hmo' : MeetsOk rg' k' jn) (hth' : k'.get i = some th') (hw : th'.status.rdvWait = none) :
    ∀ r j v (π : RdvProtocol Blk Loc Cell Info), rg'.slot r i = some (.wait j v) →
      rg'.protocol r = some π → ∀ b s n (π' : BarProtocol Blk Loc Cell Info),
        bg.slot b s = some (.pend i n) → bg.protocol b = some π' → n + 1 < π'.phases →
          π.level j < π'.level (n + 1) := fun r j v _ hs _ _ _ _ _ _ _ _ => by
  obtain ⟨m, -, h1⟩ := hmo'.slot_waits r i j v hs
  unfold Cfg.rdvWait at h1; rw [hth'] at h1; simp [hw] at h1

/-- **A barrier request answered keeps the rendezvous's agreement and the level rule across
kinds**, at the barriers' ghost state after it: the rendezvous and the other threads stay, the
moving thread waits for no meeting before or after, and its own waiting slot, if any, follows the
level rule across kinds (`hci`). -/
private theorem sync_bar_frame {bg bg' : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    (hbo : BarsOk bg k jn) (hmo : MeetsOk rg k jn) (hco : CrossOk bg rg) (hth : k.get i = some th)
    (hiw : th.status.rdvWait = none) (hth' : k'.get i = some th')
    (hiw' : th'.status.rdvWait = none) (hd' : ∀ v, th'.status ≠ .done v)
    (hj' : ∀ u f, th'.status ≠ .blocked (.join u f)) (hne : ∀ t, t ≠ i → k'.get t = k.get t)
    (hrdvs : k'.rdvs = k.rdvs) (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t) (hbo' : BarsOk bg' k' jn)
    (hview : ∀ t, t ≠ i → bg'.view t = bg.view t)
    (hci : ∀ b s n (π : BarProtocol Blk Loc Cell Info), bg'.slot b s = some (.wait i n) →
      bg'.protocol b = some π → ∀ r t p (π' : RdvProtocol Blk Loc Cell Info),
        rg.slot r t = some (.idle i p) → rg.protocol r = some π' → π'.above t p (π.level n)) :
    MeetsOk rg k' jn ∧ CrossOk bg' rg := by
  have hbw : ∀ t, t ≠ i → k'.barWait t = k.barWait t := fun t ht => by
    unfold Cfg.barWait; rw [hne t ht]
  have hrw : ∀ t, k'.rdvWait t = k.rdvWait t := fun t => by
    by_cases ht : t = i
    · subst ht; unfold Cfg.rdvWait; rw [hth, hth']; simp [hiw, hiw']
    · unfold Cfg.rdvWait; rw [hne t ht]
  refine ⟨hmo.frame hrdvs (fun t ht => ?_) hkids hrw (fun r t u p π hp hs hah => ?_),
    ⟨?_, ?_, ?_⟩⟩
  · by_cases hti : t = i
    · subst hti; exact Cfg.has_of_get hth'
    · unfold Cfg.has at ht ⊢; rw [hne t hti]; exact ht
  · by_cases hu : u = i
    · subst hu; exact ⟨th', hth', hd', fun u f e => (hj' u f e).elim⟩
    · rw [hne u hu]; exact hmo.active r t u p π hp hs hah
  · intro b s t n π r t' p π' hs hp hs' hp'
    by_cases hti : t = i
    · subst hti; exact hci b s n π hs hp r t' p π' hs' hp'
    · have hw := hbo'.slot_waits b s t n hs
      rw [hbw t hti] at hw
      obtain ⟨s₀, hs₀⟩ := hbo.waits t b n hw
      have hv : bg'.view t b s = some (π, (BarSlot.wait t n).entry π) := by
        rw [BarGhost.view_of hp hs]; simp [BarSlot.who]
      rw [hview t hti] at hv
      exact hco.bar b s₀ t n π r t' p π' hs₀ (BarGhost.view_eq_some hv).1 hs' hp'
  · intro r t j v π b s n π' hs hp hs' hp' hn
    obtain ⟨m, -, hw⟩ := hmo.slot_waits r t j v hs
    have hti : t ≠ i := by
      rintro rfl; unfold Cfg.rdvWait at hw; rw [hth] at hw; simp [hiw] at hw
    have hv : bg'.view t b s = some (π', n) := by
      rw [BarGhost.view_of hp' hs']; simp [BarSlot.who, BarSlot.entry]
    rw [hview t hti] at hv
    obtain ⟨hbp, sg, hsl, hwho, harr⟩ := BarGhost.view_eq_some hv
    cases sg with
    | idle t₁ n₁ =>
      simp only [BarSlot.who, BarSlot.entry] at hwho harr; subst hwho harr
      exact hco.rdv r _ j v π b s _ π' hs hp hsl hbp hn
    | pend t₁ n₁ => simp only [BarSlot.entry] at harr; omega
    | wait t₁ n₁ =>
      simp only [BarSlot.who] at hwho; subst hwho
      exact (wait_excl (hbo.slot_waits b s _ n₁ hsl) hw).elim
  · intro r t j v π b s n π' hs hp hs' hp' hn
    obtain ⟨m, -, hw⟩ := hmo.slot_waits r t j v hs
    have hti : t ≠ i := by
      rintro rfl; unfold Cfg.rdvWait at hw; rw [hth] at hw; simp [hiw] at hw
    have hv : bg'.view t b s = some (π', π'.phases + 2 + n) := by
      rw [BarGhost.view_of hp' hs']; simp [BarSlot.who, BarSlot.entry]
    rw [hview t hti] at hv
    obtain ⟨hbp, sg, hsl, hwho, harr⟩ := BarGhost.view_eq_some hv
    obtain ⟨o₀, -, hok₀⟩ := hbo.object b π' hbp
    cases sg with
    | pend t₁ n₁ =>
      simp only [BarSlot.who, BarSlot.entry] at hwho harr; subst hwho
      rw [show n₁ = n by omega] at hsl
      exact hco.rdv_pend r _ j v π b s n π' hs hp hsl hbp hn
    | idle t₁ n₁ =>
      simp only [BarSlot.entry] at harr; have := hok₀.idle_le hsl; omega
    | wait t₁ n₁ =>
      simp only [BarSlot.entry] at harr
      have := hok₀.slot s (hok₀.wait_lt hsl); rw [hsl] at this; have := this.1; omega

/-- **A rendezvous request answered keeps the barriers' agreement and the level rule across
kinds**, at the rendezvous's ghost state after it: symmetric to `sync_bar_frame`. -/
private theorem sync_rdv_frame {bg : BarGhost Blk Loc Cell Info}
    {rg rg' : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hbo : BarsOk bg k jn) (hmo : MeetsOk rg k jn) (hco : CrossOk bg rg)
    (hth : k.get i = some th) (hiw : th.status.barWait = none) (hth' : k'.get i = some th')
    (hiw' : th'.status.barWait = none) (hd' : ∀ v, th'.status ≠ .done v)
    (hj' : ∀ u f, th'.status ≠ .blocked (.join u f)) (hne : ∀ t, t ≠ i → k'.get t = k.get t)
    (hbars : k'.bars = k.bars) (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t) (hmo' : MeetsOk rg' k' jn)
    (hview : ∀ t, t ≠ i → rg'.view t = rg.view t)
    (hci : ∀ r j v (π : RdvProtocol Blk Loc Cell Info), rg'.slot r i = some (.wait j v) →
      rg'.protocol r = some π → ∀ b s n (π' : BarProtocol Blk Loc Cell Info),
        bg.slot b s = some (.idle i n) → bg.protocol b = some π' → n < π'.phases →
          π.level j < π'.level n)
    (hcip : ∀ r j v (π : RdvProtocol Blk Loc Cell Info), rg'.slot r i = some (.wait j v) →
      rg'.protocol r = some π → ∀ b s n (π' : BarProtocol Blk Loc Cell Info),
        bg.slot b s = some (.pend i n) → bg.protocol b = some π' → n + 1 < π'.phases →
          π.level j < π'.level (n + 1)) :
    BarsOk bg k' jn ∧ CrossOk bg rg' := by
  have hrw : ∀ t, t ≠ i → k'.rdvWait t = k.rdvWait t := fun t ht => by
    unfold Cfg.rdvWait; rw [hne t ht]
  have hbw : ∀ t, k'.barWait t = k.barWait t := fun t => by
    by_cases ht : t = i
    · subst ht; unfold Cfg.barWait; rw [hth, hth']; simp [hiw, hiw']
    · unfold Cfg.barWait; rw [hne t ht]
  refine ⟨hbo.frame hbars (fun t ht => ?_) hkids hbw (fun b s u n π hp hs hn => ?_)
    (fun b s u n π hp hs hn => ?_), ⟨?_, ?_, ?_⟩⟩
  · by_cases hti : t = i
    · subst hti; exact Cfg.has_of_get hth'
    · unfold Cfg.has at ht ⊢; rw [hne t hti]; exact ht
  · by_cases hu : u = i
    · subst hu; exact ⟨th', hth', hd', fun u f e => (hj' u f e).elim⟩
    · rw [hne u hu]; exact hbo.active b s u n π hp hs hn
  · by_cases hu : u = i
    · subst hu; exact ⟨th', hth', hd', fun u f e => (hj' u f e).elim⟩
    · rw [hne u hu]; exact hbo.active_pend b s u n π hp hs hn
  · intro b s t n π r t' p π' hs hp hs' hp'
    have hw := hbo.slot_waits b s t n hs
    have hti : t ≠ i := by
      rintro rfl; rw [Cfg.barWait_of_get hth, hiw] at hw; cases hw
    have hv : rg'.view t r t' = some (π', p) := by
      rw [rview_of hp' hs']; simp [RSlot.who, RSlot.pos]
    rw [hview t hti] at hv
    obtain ⟨π₁, sg, hrp, hsl, hwho, hy⟩ := rview_eq_some hv
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, hpos⟩ := hy
    cases sg with
    | idle u p₁ =>
      simp only [RSlot.who, RSlot.pos] at hwho hpos; subst hwho hpos
      exact hco.bar b s _ n π r t' _ π' hs hp hsl hrp
    | wait j w =>
      simp only [RSlot.who] at hwho; subst hwho
      obtain ⟨m, -, hw'⟩ := hmo.slot_waits r _ j w hsl
      exact (wait_excl hw hw').elim
  · intro r t j v π b s n π' hs hp hs' hp' hn
    by_cases hti : t = i
    · subst hti; exact hci r j v π hs hp b s n π' hs' hp' hn
    · obtain ⟨m, -, hw⟩ := hmo'.slot_waits r t j v hs
      rw [hrw t hti] at hw
      obtain ⟨j₀, hs₀, -⟩ := hmo.waits t r m v hw
      have hv : rg'.view t r t = some (π, j + 1) := by
        rw [rview_of hp hs]; simp [RSlot.who, RSlot.pos]
      rw [hview t hti] at hv
      obtain ⟨π₁, sg, hrp, hsl, -, hy⟩ := rview_eq_some hv
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, hpos⟩ := hy
      rw [hs₀] at hsl; cases hsl
      simp only [RSlot.pos, Nat.add_right_cancel_iff] at hpos
      subst hpos
      exact hco.rdv r t _ v π b s n π' hs₀ hrp hs' hp' hn
  · intro r t j v π b s n π' hs hp hs' hp' hn
    by_cases hti : t = i
    · subst hti; exact hcip r j v π hs hp b s n π' hs' hp' hn
    · obtain ⟨m, -, hw⟩ := hmo'.slot_waits r t j v hs
      rw [hrw t hti] at hw
      obtain ⟨j₀, hs₀, -⟩ := hmo.waits t r m v hw
      have hv : rg'.view t r t = some (π, j + 1) := by
        rw [rview_of hp hs]; simp [RSlot.who, RSlot.pos]
      rw [hview t hti] at hv
      obtain ⟨π₁, sg, hrp, hsl, -, hy⟩ := rview_eq_some hv
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, hpos⟩ := hy
      rw [hs₀] at hsl; cases hsl
      simp only [RSlot.pos, Nat.add_right_cancel_iff] at hpos
      subst hpos
      exact hco.rdv_pend r t _ v π b s n π' hs₀ hrp hs' hp' hn

/-- Provisional: the parameter `jn` and the premise `hjn` (CONTRIBUTING, "Stability tiers"). A stuck
pool has no thread waiting for a meeting that has no result, by `sync_no_stuck`. -/
private theorem sync_rdv_live {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn) (hc : CrossOk bg rg)
    (hjn : k.JoinsLive jn)
    (u r : Tid) (n : Nat) (v : List Nat) (o : Rdv) (hw : k.rdvWait u = some (r, n, v))
    (ho : k.rdv? r = some o)
    (hres : o.result n = none) : k.stuck = false := by
  cases hk : k.stuck with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, hs, hn⟩ := hm.waits u r n v hw
    obtain ⟨π, hr⟩ := Option.isSome_iff_exists.1 (hm.slot_protocol r u _ hs)
    obtain ⟨o', ho', hok⟩ := hm.object r π hr
    rw [ho] at ho'; cases ho'
    cases hf : rg.fin r j with
    | false => exact (sync_no_stuck hb hm hc hk (π.level j) hjn).2 r π u j v hr rfl hs hf
    | true => have := hok.result_isSome hn hf; rw [hres] at this; cases this

section Obligations

variable {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}

/-- The phase rule's leave at the views' barrier part, for any blocked assertion stronger than the
specification's. -/
private theorem barObligation_of (hob : syncObligation cy rc Inv Wt)
    (rv : RdvView Blk Loc Cell Info) (kd : Nat)
    {Wt' : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R →
      SAssn Blk Loc Cell Info σ E}
    (hW : ∀ j x w wt o s h a, Wt' j x w wt o s h a → barWt Wt rv kd j x w wt o s h a) :
    barObligation cy (barInv Inv rv kd) Wt' :=
  fun j x v b n c sl π o s h a hv Ws G hG hC ha =>
    hob.1 j x (v.1, v.2, rv, kd) b n c sl π o s h a hv Ws G hG hC
      (MProp.sep_mono_l (fun _ h' => hW _ _ _ _ _ _ _ _ h') ha)

/-- The phase rule's blocked assertion, with the level rule across kinds at the phase `n` it waits
for at barrier `b`, read on a slot of `b` past it in the view: what an arrival at `b` keeps to its
wait. -/
private def barWtX (rv : RdvView Blk Loc Cell Info) (kd : Nat) (b : Tid) :
    Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E :=
  fun j x w wt o s h a => barWt Wt rv kd j x w wt o s h a ∧
    ∀ n c sl (π : BarProtocol Blk Loc Cell Info), wt = .bar (.phase b n c) →
      w.2 b sl = some (π, n + 1) →
      ∀ r t (π' : RdvProtocol Blk Loc Cell Info) p, rv r t = some (π', p) →
        π'.above t p (π.level n)

/-- A member's arrival's assertion, with the level rule across kinds kept to its wait; a
completion's, which does not wait, as it is. -/
private theorem arrive_assn {bg : BarGhost Blk Loc Cell Info} {i : Tid} {x : X} {p : Perms X}
    {rv : RdvView Blk Loc Cell Info} {kd : Nat} {b : Tid} {key : BKey} {c : C} {opt : ArrOpt}
    {os : Orc} {s : σ} {h : List E} {a : Res Blk Loc Cell Info}
    (ha : syncRequestAssn cy.carryIn rc.meetIn Inv Wt i x (p, bg.view i, rv, kd)
      (.arrive b key c opt) os s h a) :
    barRequestAssn cy.carryIn (barInv Inv rv kd) (barWtX (Wt := Wt) rv kd b) i x (p, bg.view i)
      (.arrive b key c opt) os s h a := by
  obtain ⟨hcross, ha⟩ := ha
  cases har : opt.arrives with
  | false =>
    simp only [barRequestAssn, har] at ha ⊢
    exact ha
  | true =>
    simp only [barRequestAssn, har] at ha ⊢
    cases hwt : opt.wait with
    | false => simp only [hwt] at ha ⊢; exact ha
    | true =>
      simp only [hwt] at ha ⊢
      obtain ⟨h0, sl, π, n, hv, hsl, hn, hkey, hlv, htx, hp, hk, W, hW1, hW2, hW3, hW⟩ := ha
      refine ⟨h0, sl, π, n, hv, hsl, hn, hkey, hlv, htx, hp, hk, W, hW1, hW2, hW3, ?_⟩
      refine sep_mono (fun a' hw => ⟨hw, ?_⟩) a hW
      intro m c' sl' π₁ hwt hv₁ r t π' p' hrv
      simp only [Wait.bar.injEq, BarReq.phase.injEq] at hwt
      obtain ⟨-, rfl, -⟩ := hwt
      have hπ : π₁ = π := by
        simp only at hv₁; rw [BarView.arriveSet_apply] at hv₁
        split at hv₁
        · cases hv₁; rfl
        · unfold BarView.without at hv₁
          split at hv₁
          · cases hv₁
          · have e1 := (BarGhost.view_eq_some hv₁).1
            have e2 := (BarGhost.view_eq_some hv).1
            rw [e2] at e1; cases e1; rfl
      subst hπ
      exact hcross sl π₁ n hv hn r t π' p' hrv

end Obligations

section Carry

/-- **A thread waiting for a meeting** waits for no phase, exists, and is neither finished nor
waiting for a join. -/
private theorem rdvWait_some {k : Cfg σ μ E C R} {u : Tid} {x : Tid × Nat × List Nat}
    (h : k.rdvWait u = some x) : k.barWait u = none ∧ ∃ th : Thr σ μ E C R, k.get u = some th ∧
      (∀ r, th.status ≠ .done r) ∧ ∀ u' f, th.status ≠ .blocked (.join u' f) := by
  unfold Cfg.rdvWait at h
  cases hg : k.get u with
  | none => rw [hg] at h; cases h
  | some th =>
    rw [hg] at h
    simp only [Option.bind_some] at h
    obtain ⟨r, n, v, f, hst⟩ :
        ∃ r n v f, th.status = .blocked (.bar (.rdv (.gathered r n v f))) := by
      revert h
      cases th.status with
      | blocked w =>
        cases w with
        | bar q =>
          cases q with
          | rdv q' =>
            cases q' with
            | gathered r n v f => intro _; exact ⟨r, n, v, f, rfl⟩
            | _ => intro h; simp [Status.rdvWait] at h
          | _ => intro h; simp [Status.rdvWait] at h
        | _ => intro h; simp [Status.rdvWait] at h
      | _ => intro h; simp [Status.rdvWait] at h
    exact ⟨(by rw [Cfg.barWait_of_get hg, hst]; rfl), th, rfl,
      (fun _ e => by rw [hst] at e; cases e), (fun _ _ e => by rw [hst] at e; cases e)⟩

/-- **A member waits at one meeting at most**, at rendezvous agreeing with their ghost state. -/
private theorem wait_same {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (hm : MeetsOk rg k jn) {r r' t : Tid} {j j' : Nat} {v v' : List Nat}
    (h1 : rg.slot r t = some (.wait j v)) (h2 : rg.slot r' t = some (.wait j' v')) :
    r' = r ∧ j' = j := by
  obtain ⟨n₁, hn₁, hw₁⟩ := hm.slot_waits r t j v h1
  obtain ⟨n₂, hn₂, hw₂⟩ := hm.slot_waits r' t j' v' h2
  rw [hw₁] at hw₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hw₂
  obtain ⟨rfl, rfl, -⟩ := hw₂
  obtain ⟨π, hp⟩ := Option.isSome_iff_exists.1 (hm.slot_protocol r t _ h1)
  obtain ⟨o, -, hok⟩ := hm.object r π hp
  exact ⟨rfl, hok.nmInj j' j n₁ hn₂ hn₁⟩

/-- **A share-out keeps the level rule across kinds**: an entry handed out goes from a member
waiting at the meeting to another member waiting there, which waits at no other meeting. -/
private theorem crossOk_reassign {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R} (hc : CrossOk bg rg) (hm : MeetsOk rg k jn)
    {L : List Tid} {G : Tid → BarView Blk Loc Cell Info} {r : Tid} {j : Nat}
    (hG : ∀ u ∈ L, ∀ b s y, G u b s = some y →
      ∃ t m v, bg.slot b s = some (.idle t m) ∧ rg.slot r t = some (.wait j v))
    (hL : ∀ u ∈ L, ∃ v, rg.slot r u = some (.wait j v)) : CrossOk (bg.reassign L G) rg := by
  have hsl : ∀ b s, (bg.reassign L G).slot b s = bg.slot b s ∨
      ∃ u ∈ L, ∃ t m v, bg.slot b s = some (.idle t m) ∧ rg.slot r t = some (.wait j v) ∧
        (bg.reassign L G).slot b s = some (.idle u m) := by
    intro b s
    rcases bg.reassign_slot L G b s with e | ⟨u, hu, hy, e⟩
    · exact .inl e
    · obtain ⟨y, hy'⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨t, m, v, hs, hw⟩ := hG u hu b s y hy'
      exact .inr ⟨u, hu, t, m, v, hs, hw, by rw [e, hs]; rfl⟩
  refine ⟨fun b s t n π r' t' p π' hs hp hs' hp' => ?_,
    fun r' t j' v π b s n π' hs hp hs' hp' hn => ?_,
    fun r' t j' v π b s n π' hs hp hs' hp' hn => ?_⟩
  · rcases hsl b s with e | ⟨u, _, _, _, _, _, _, e⟩ <;> rw [e] at hs
    · exact hc.bar b s t n π r' t' p π' hs hp hs' hp'
    · cases hs
  · rcases hsl b s with e | ⟨u, hu, t₀, m, v₀, hs₀, hw₀, e⟩
    · rw [e] at hs'; exact hc.rdv r' t j' v π b s n π' hs hp hs' hp' hn
    · rw [e] at hs'
      simp only [Option.some.injEq, BarSlot.idle.injEq] at hs'
      obtain ⟨rfl, rfl⟩ := hs'
      obtain ⟨vu, hvu⟩ := hL u hu
      obtain ⟨rfl, rfl⟩ := wait_same hm hvu hs
      exact hc.rdv r' t₀ j' v₀ π b s m π' hw₀ hp hs₀ hp' hn
  · rcases hsl b s with e | ⟨u, _, _, _, _, _, _, e⟩ <;> rw [e] at hs'
    · exact hc.rdv_pend r' t j' v π b s n π' hs hp hs' hp' hn
    · cases hs'

/-- The barriers' ghost state `bg'` after a barrier move, taking back the entries in transit
through a meeting and the record of what was handed in from `bg`, before the move: no barrier move
reads or changes them. -/
private def keepMeets (bg' bg : BarGhost Blk Loc Cell Info) : BarGhost Blk Loc Cell Info :=
  { bg' with mtransit := bg.mtransit, mcarried := bg.mcarried }

/-- **A barrier request answered keeps what meetings carry**, at the barriers' ghost state after it
with the entries in transit taken back (`keepMeets`, `MeetCarryOk.bar`): an entry in transit is an
idle slot of a member waiting at a meeting, which keeps its view and waits for no phase, so keeps
its slot; the moving thread, which waits for no meeting, sees its whole view. -/
private theorem sync_bar_carry {bg bg' : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} (hbo : BarsOk bg k jn)
    (hmc : MeetCarryOk rc bg rg) (hmo' : MeetsOk rg k' jn) (hbo' : BarsOk bg' k' jn)
    (hiw : ∀ r j v, rg.slot r i ≠ some (.wait j v))
    (hview : ∀ t, t ≠ i → bg'.view t = bg.view t) :
    MeetCarryOk rc (keepMeets bg' bg) rg ∧ (keepMeets bg' bg).mview i = bg'.view i := by
  have hti : ∀ r t j v, rg.slot r t = some (.wait j v) → t ≠ i := fun r t j v hw e => by
    rw [e] at hw; exact hiw r j v hw
  have h' : MeetCarryOk rc (keepMeets bg' bg) rg := by
    refine hmc.bar (fun b s t m hs hm => ?_) (fun r t j v hw => hview t (hti r t j v hw))
    obtain ⟨⟨r, j⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨t', m', v, hs', hw⟩ := hmc.transit b s r j e
    rw [hs] at hs'
    simp only [Option.some.injEq, BarSlot.idle.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    obtain ⟨π, hp⟩ := Option.isSome_iff_exists.1 (hbo.slot_protocol b s _ hs)
    obtain ⟨o, -, hok⟩ := hbo.object b π hp
    have hle := hok.idle_le hs
    have hv : bg'.view t b s = some (π, m) := by
      rw [hview t (hti r t j v hw), BarGhost.view_of hp hs]; simp [BarSlot.who, BarSlot.entry]
    obtain ⟨-, sg, hsg, hwho, hen⟩ := BarGhost.view_eq_some hv
    obtain ⟨n₀, -, hrw⟩ := hmo'.slot_waits r t j v hw
    cases sg with
    | idle t₁ m₁ =>
      simp only [BarSlot.who, BarSlot.entry] at hwho hen; rw [hwho, hen] at hsg; exact hsg
    | wait t₁ m₁ =>
      simp only [BarSlot.who] at hwho; rw [hwho] at hsg
      exact (wait_excl (hbo'.slot_waits b s t m₁ hsg) hrw).elim
    | pend t₁ m₁ => simp only [BarSlot.entry] at hen; omega
  exact ⟨h', h'.mview_eq hiw⟩

end Carry

/-! ## How a move changes the rendezvous slots -/

/-- **A move of thread `i`'s own slot of rendezvous `r`, of protocol `π`, at request `q`**: an
arrival takes it from position `p` to waiting at the first meeting `j ≥ p` that lists `i`, one `i`
attends; a leave takes it from waiting at `j` to position `j + 1`; a quit removes it, as
`π.Quits` allows at its position. Provisional. -/
def RdvSlotMove (π : RdvProtocol Blk Loc Cell Info) (q : BarReq C) (r i : Tid) :
    Option RSlot → Option RSlot → Prop
  | some (.idle h p), some (.wait j v) =>
      h = i ∧ (∃ key ms kd f, q = .rdv (.meet r key ms v kd f)) ∧
      p ≤ j ∧ j < π.meetings ∧ i ∈ π.live j ∧ ∀ j', p ≤ j' → j' < j → i ∉ π.mem j'
  | some (.wait j _), some (.idle h p) =>
      h = i ∧ p = j + 1 ∧ ∃ n val f, q = .rdv (.gathered r n val f)
  | some (.idle h p), none => h = i ∧ π.Quits i p ∧ ∃ kd c, q = .rdv (.quit r kd c)
  | _, _ => False

/-- **How thread `i`'s request `q` moves the rendezvous slots**: every rendezvous keeps its
protocol; a rendezvous the move creates has every slot at position `0`; a slot of a rendezvous that
existed changes only if it is `i`'s own slot, as `RdvSlotMove` says. Provisional. -/
def RdvSlotStep (rg rg' : RdvGhost Blk Loc Cell Info) (i : Tid) (q : BarReq C) : Prop :=
  (∀ r π, rg.protocol r = some π → rg'.protocol r = some π) ∧
  (∀ r π, rg.protocol r = none → rg'.protocol r = some π →
    (∀ t sg, rg'.slot r t = some sg → sg.pos = 0) ∧ ∀ t ∈ π.slots, rg'.slot r t ≠ none) ∧
  ∀ r π t, rg.protocol r = some π → rg'.slot r t ≠ rg.slot r t →
    t = i ∧ RdvSlotMove π q r i (rg.slot r t) (rg'.slot r t)

/-- **A move that changes no rendezvous slot** moves them as `RdvSlotStep` says. Provisional. -/
theorem RdvSlotStep.refl (rg : RdvGhost Blk Loc Cell Info) (i : Tid) (q : BarReq C) :
    RdvSlotStep rg rg i q :=
  ⟨fun _ _ h => h, fun _ _ h h' => (by rw [h] at h'; cases h'), fun _ _ _ _ h => (h rfl).elim⟩

/-- **A move of thread `i`'s own slot only**: a move that keeps the protocols and every slot but
`i`'s own slot of rendezvous `r`, which it moves as `RdvSlotMove` says, moves the slots as
`RdvSlotStep` says. Provisional. -/
theorem RdvSlotStep.of_own {rg rg' : RdvGhost Blk Loc Cell Info} {i r : Tid} {q : BarReq C}
    {π : RdvProtocol Blk Loc Cell Info} (hP : rg'.protocol = rg.protocol)
    (hp : rg.protocol r = some π)
    (hS : ∀ r' t, ¬(r' = r ∧ t = i) → rg'.slot r' t = rg.slot r' t)
    (hm : RdvSlotMove π q r i (rg.slot r i) (rg'.slot r i)) : RdvSlotStep rg rg' i q := by
  refine ⟨fun r' π' h => by rw [hP]; exact h, fun r' π' h h' => (by rw [hP, h] at h'; cases h'), ?_⟩
  intro r' π' t hp' hne
  by_cases e : r' = r ∧ t = i
  · obtain ⟨rfl, rfl⟩ := e
    rw [hp] at hp'; cases hp'
    exact ⟨rfl, hm⟩
  · exact (hne (hS r' t e)).elim

/-- **A creation's slots**: thread `i`'s creation of a rendezvous `r` that had no protocol moves
the slots as `RdvSlotStep` says, every slot of `r` at position `0`. Provisional. -/
theorem RdvSlotStep.create {rg : RdvGhost Blk Loc Cell Info} {r i : Tid}
    {π : RdvProtocol Blk Loc Cell Info} (q : BarReq C) (hr : rg.protocol r = none) :
    RdvSlotStep rg (rg.create r π i) i q := by
  refine ⟨fun r' π' h => ?_, fun r' π' h h' => ?_, fun r' π' t h hne => ?_⟩
  · have e : r' ≠ r := fun e => by rw [e, hr] at h; cases h
    simp [RdvGhost.create, e, h]
  · by_cases e : r' = r
    · have hπ : π' = π := by
        simp only [RdvGhost.create, ite_eq_left e] at h'; cases h'; rfl
      subst hπ
      refine ⟨fun t sg hs => ?_, fun t ht => ?_⟩
      · simp only [RdvGhost.create, ite_eq_left e] at hs
        split at hs
        · cases hs; rfl
        · cases hs
      · simp [RdvGhost.create, e, ht]
    · simp only [RdvGhost.create, ite_eq_right e] at h'
      rw [h] at h'; cases h'
  · have e : r' ≠ r := fun e => by rw [e, hr] at h; cases h
    exact (hne (by simp [RdvGhost.create, e])).elim

section Done

variable {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
  {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}

/-- **The combined answer from the barriers' one**: the barriers' ghost state after the move, with
the entries in transit through a meeting taken back (`keepMeets`), beside the rendezvous's,
unchanged. -/
private theorem sync_bar_done {g₀ : Ghost X} {bg : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {kd kd' : Tid → Nat}
    {g₁ : Ghost X × BarGhost Blk Loc Cell Info} {k' : Cfg σ μ E C R} {i : Tid} {q : BarReq C}
    {st : Status μ C R} {x : X} {os : Orc} {s : σ} {h : List E} {a a₁ a₂ : Res Blk Loc Cell Info}
    (hok : SyncOkJ cy (g₁.1, keepMeets g₁.2 bg, rg, kd') k' rc jn)
    (hmi : (keepMeets g₁.2 bg).mview i = g₁.2.view i) (hix : g₁.1.ix = g₀.ix)
    (hv : ∀ j, j ≠ i → (g₁.1.perms j, g₁.2.view j) = (g₀.perms j, bg.view j))
    (hkd : ∀ j, j ≠ i → kd' j = kd j) (h12 : Res.Join a₁ a₂ a) (hB : rdvsHeld rg a₂)
    (hA : (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
        (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
        (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x
          (g₁.1.perms i, g₁.2.view i, rg.view i, kd' i) st os s h ∗
      barsHeld g₁.2 k') a₁) (hho1 : g₁.1.hold = g₀.hold := by first | rfl | assumption | simp only [*]) :
    ∃ g' : SyncG X Blk Loc Cell Info, SyncOkJ cy g' k' rc jn ∧ g'.1.ix = g₀.ix ∧ g'.1.hold = g₀.hold ∧
      (∀ j, j ≠ i → g'.view j = SyncG.view (g₀, bg, rg, kd) j) ∧
      (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
          (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x (g'.view i) st os s h ∗
        syncHeld g' k') a ∧ RdvSlotStep rg g'.2.2.1 i q := by
  refine ⟨(g₁.1, keepMeets g₁.2 bg, rg, kd'), hok, hix, hho1, fun j hj => ?_, ?_, RdvSlotStep.refl rg i q⟩
  · have e := hv j hj
    simp only [Prod.mk.injEq] at e
    show (g₁.1.perms j, (keepMeets g₁.2 bg).mview j, rg.view j, kd' j) =
      (g₀.perms j, bg.mview j, rg.view j, kd j)
    rw [e.1, BarGhost.mview_congr (bg' := keepMeets g₁.2 bg) (bg := bg) rfl e.2, hkd j hj]
  · have hvi : SyncG.view (g₁.1, keepMeets g₁.2 bg, rg, kd') i =
        (g₁.1.perms i, g₁.2.view i, rg.view i, kd' i) := by
      show (g₁.1.perms i, (keepMeets g₁.2 bg).mview i, rg.view i, kd' i) = _
      rw [hmi]
    rw [hvi]
    unfold syncHeld
    exact sep_assoc_r ⟨a₁, a₂, h12, hA, hB⟩

/-- **The combined answer from the rendezvous's one**: the rendezvous's ghost state and counts
after the move beside the barriers' ghost state after it `bg'`, which differs from `bg` only by
what a meeting carries, the other threads' views without entries in transit kept. -/
private theorem sync_rdv_done {g₀ : Ghost X} {bg bg' : BarGhost Blk Loc Cell Info}
    {rg : RdvGhost Blk Loc Cell Info} {kd : Tid → Nat} {g₁ : RdvG X Blk Loc Cell Info}
    {k' : Cfg σ μ E C R} {i : Tid} {q : BarReq C} {st : Status μ C R} {x : X} {os : Orc} {s : σ}
    {h : List E} {a a₁ a₂ : Res Blk Loc Cell Info}
    (hok : SyncOkJ cy (g₁.1, bg', g₁.2.1, g₁.2.2) k' rc jn) (hix : g₁.1.ix = g₀.ix)
    (hv : ∀ j, j ≠ i → (g₁.1.perms j, g₁.2.1.view j, g₁.2.2 j) = (g₀.perms j, rg.view j, kd j))
    (hbv : ∀ j, j ≠ i → bg'.mview j = bg.mview j)
    (h12 : Res.Join a₁ a₂ a) (hB : barsHeld bg' k' a₂)
    (hA : (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
        (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
        (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x
          (g₁.1.perms i, bg'.mview i, g₁.2.1.view i, g₁.2.2 i) st os s h ∗
          rdvsHeld g₁.2.1) a₁) (hrs : RdvSlotStep rg g₁.2.1 i q) (hho1 : g₁.1.hold = g₀.hold := by first | rfl | assumption | simp only [*]) :
    ∃ g' : SyncG X Blk Loc Cell Info, SyncOkJ cy g' k' rc jn ∧ g'.1.ix = g₀.ix ∧ g'.1.hold = g₀.hold ∧
      (∀ j, j ≠ i → g'.view j = SyncG.view (g₀, bg, rg, kd) j) ∧
      (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
          (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x (g'.view i) st os s h ∗
        syncHeld g' k') a ∧ RdvSlotStep rg g'.2.2.1 i q := by
  refine ⟨(g₁.1, bg', g₁.2.1, g₁.2.2), hok, hix, hho1, fun j hj => ?_, ?_, hrs⟩
  · have e := hv j hj
    simp only [Prod.mk.injEq] at e
    show (g₁.1.perms j, bg'.mview j, g₁.2.1.view j, g₁.2.2 j) =
      (g₀.perms j, bg.mview j, rg.view j, kd j)
    rw [e.1, e.2.1, e.2.2, hbv j hj]
  · unfold syncHeld
    exact sep_swap_out ⟨a₁, a₂, h12, hA, hB⟩

end Done

/-- **The requests' moves, with the rendezvous slots**: `syncGhost_bar_step`, the move also
changing the rendezvous slots only as `RdvSlotStep` says: a barrier request changes none, a
creation adds a rendezvous whose slots are all at position `0`, and an arrival at a meeting, a
leave or a quit moves only the thread's own slot (`RdvSlotMove`). Provisional. -/
theorem syncGhost_bar_step_slots
    {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : syncObligation cy rc Inv Wt) {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    (hok : SyncOkJ cy g k rc jn) (_hjd : JoinedDone k) (_hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    {th' : Thr σ μ E C R} (hth' : k'.get i = some th') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (syncRequestAssn cy.carryIn rc.meetIn Inv Wt i x (g.view i) r os s h ∗ syncHeld g k) a) :
    ∃ g' : SyncG X Blk Loc Cell Info, SyncOkJ cy g' k' rc jn ∧ g'.1.ix = g.1.ix ∧ g'.1.hold = g.1.hold ∧
      (∀ j, j ≠ i → g'.view j = g.view j) ∧
      (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
          (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x (g'.view i) th'.status os s h ∗
        syncHeld g' k') a ∧ RdvSlotStep g.2.2.1 g'.2.2.1 i r := by
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨hho, hbo, hmo, hko, hco, hca, hmc⟩ := hok
  obtain ⟨hne, hkids⟩ := barMove_ok_get hth hb hth'
  unfold syncHeld at ha
  -- a thread at a request that is no leave of a meeting holds no entry in transit
  have hviewI : th.status.rdvWait = none →
      SyncG.view (g₀, bg, rg, kd) i = (g₀.perms i, bg.view i, rg.view i, kd i) := fun hw => by
    show (g₀.perms i, bg.mview i, rg.view i, kd i) = _
    rw [hmc.mview_eq (hmo.noWait hth hw)]
  cases r with
  | new n st f eo =>
    rw [hviewI (by rw [hst]; rfl)] at ha
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_assoc_l ha
    -- the id the clause names is the one the pool gives
    have hnx : th.next = i.child (kd i) := by
      show th.id.child th.kids = i.child (kd i)
      rw [Cfg.get_id hth]; exact congrArg i.child (hko i th hth).symm
    have hA₀ : (barNewAssn (barInv Inv (rg.view i) (kd i + 1)) i x (g₀.perms i, bg.view i) n st f
        th.next os s h ∗ barsHeld bg k) a₁ := by
      rw [hnx]; exact hA
    obtain ⟨bg', hho', hbo', hv, hA', hca'⟩ := barGhost_step_new_at
      (Inv := barInv Inv (rg.view i) (kd i + 1))
      (g := (g₀, bg)) ⟨hho, hbo⟩ hca hth hst hA₀
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, -, rfl⟩ := hb
    have hg : ∀ t, (k.create i th n st (f th.next) eo).get t = if t = i then
        some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
      Cfg.get_upd_of (k := k) hth rfl
    have e := hth'
    rw [hg, ite_eq_left rfl] at e
    cases e
    have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
      (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo' hv
      (noWait_bar hbo' hth' rfl)
    have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' (hmo.noWait hth (by rw [hst]; rfl)) hv
    have hkb : kidsBump kd i i = kd i + 1 := by simp [kidsBump]
    refine sync_bar_done (g₁ := (g₀, bg')) (kd' := kidsBump kd i)
      ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne
        (by show kidsBump kd i i = th.kids + 1; rw [hkb, show kd i = th.kids from hko i th hth])
        (fun t ht => by simp [kidsBump, ht]), { hfr.2 with }, { hca' with }, hmc'.1⟩
      hmc'.2 rfl (fun j hj => congrArg (Prod.mk (g₀.perms j)) (hv j hj))
      (fun j hj => by simp [kidsBump, hj]) h12 hB ?_
    show (Inv i x (g₀.perms i, bg'.view i, rg.view i, kidsBump kd i i) (f th.next) os s h ∗ _) a₁
    rw [hkb]; exact hA'
  | arrive b key c opt =>
    rw [hviewI (by rw [hst]; rfl)] at ha
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_assoc_l ha
    obtain ⟨g₁, ⟨hho', hbo', hca'⟩, hix, hg1, hv, hA'⟩ := barGhost_bar_step (Post := Post)
      (Inv := barInv Inv (rg.view i) (kd i)) (Wt := barWtX (Wt := Wt) (rg.view i) (kd i) b)
      (g := (g₀, bg)) (barObligation_of hob (rg.view i) (kd i) fun _ _ _ _ _ _ _ _ h' => h'.1)
      ⟨hho, hbo⟩ hca hth hst hb hth' (MProp.sep_mono_l (fun _ h' => arrive_assn h') hA)
    have hview : ∀ t, t ≠ i → g₁.2.view t = bg.view t := fun t ht => (Prod.mk.inj (hv t ht)).2
    have hiw0 := hmo.noWait hth (by rw [hst]; rfl)
    cases har : opt.arrives with
    | true =>
      cases hwt : opt.wait with
      | false =>
        -- a member's arrival that does not wait: it resumes at once, as a completion does
        have hopt : opt = { kd := opt.kd, tx := opt.tx, wait := false,
                            noComplete := opt.noComplete, txBound := opt.txBound,
                            needTested := opt.needTested, noExcess := opt.noExcess } := by
          obtain ⟨_, _, _, ⟨-, h0⟩, -⟩ := hA
          simp only [barRequestAssn, har, hwt] at h0; exact h0.1
        generalize opt.kd = dk at hopt
        generalize opt.tx = tx at hopt
        generalize opt.noComplete = nc at hopt
        generalize opt.txBound = tb at hopt
        generalize opt.needTested = nt at hopt
        generalize opt.noExcess = ne at hopt
        subst hopt
        simp only [Cfg.barMove] at hb
        cases ho : k.bar? b with
        | none => simp [ho] at hb
        | some o =>
          simp only [ho] at hb
          cases harr : o.arrive i
              { key, tx, noComplete := nc, txBound := tb, needTested := nt, noExcess := ne } with
          | error why => simp [harr] at hb
          | ok o' =>
            simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
            obtain ⟨-, -, rfl⟩ := hb
            have e := hth'
            rw [Cfg.get_upd_status (k := k.setBar o') hth, ite_eq_left rfl] at e
            cases e
            have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
              (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
              hview (noWait_bar hbo' hth' rfl)
            have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' hiw0 hview
            exact sync_bar_done (kd' := kd)
              ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
                { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB hA'
      | true =>
        -- a member's arrival: it waits for its phase, its slot past it under the level rule across
        -- kinds
        have hopt : opt = { kd := opt.kd, tx := opt.tx, txBound := opt.txBound,
                            needTested := opt.needTested, noExcess := opt.noExcess } := by
          obtain ⟨_, _, _, ⟨-, h0⟩, -⟩ := hA
          simp only [barRequestAssn, har, hwt] at h0; exact h0.1
        generalize opt.kd = dk at hopt
        generalize opt.tx = tx at hopt
        generalize opt.txBound = tb at hopt
        generalize opt.needTested = nt at hopt
        generalize opt.noExcess = ne at hopt
        subst hopt
        simp only [Cfg.barMove] at hb
        cases ho : k.bar? b with
        | none => simp [ho] at hb
        | some o =>
          simp only [ho] at hb
          cases harr : o.arrive i { key, tx, txBound := tb, needTested := nt, noExcess := ne } with
          | error why => simp [harr] at hb
          | ok o' =>
            simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
            obtain ⟨-, -, rfl⟩ := hb
            have e := hth'
            rw [Cfg.get_upd_status (k := k.setBar o') hth, ite_eq_left rfl] at e
            cases e
            obtain ⟨a₃, a₄, h34, ⟨hW, hQ⟩, hR⟩ := hA'
            have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
              (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
              hview
              (fun b' s₁ n₁ π hs hp r t p π' hs' hp' => by
                have hw := hbo'.slot_waits b' s₁ i n₁ hs
                rw [Cfg.barWait_of_get hth'] at hw
                simp [Status.barWait, ArrOpt.after] at hw
                obtain ⟨rfl, rfl⟩ := hw
                refine hQ o.phase c s₁ π rfl ?_ r t π' p ?_
                · show g₁.2.view i b s₁ = _
                  rw [BarGhost.view_of hp hs]; simp [BarSlot.who, BarSlot.entry]
                · rw [rview_of hp' hs']; simp [RSlot.who, RSlot.pos])
            have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' hiw0 hview
            exact sync_bar_done (kd' := kd)
              ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
                { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB ⟨a₃, a₄, h34, hW, hR⟩
    | false =>
      -- a completion: it does not wait, and resumes at once, as a drop does
      have hopt : opt = { kd := opt.kd, tx := opt.tx, wait := false, arrives := false,
                          txBound := opt.txBound } := by
        obtain ⟨_, _, _, ⟨-, h0⟩, -⟩ := hA
        simp only [barRequestAssn, har] at h0; exact h0.1
      generalize opt.kd = dk at hopt
      generalize opt.tx = tx at hopt
      generalize opt.txBound = tb at hopt
      subst hopt
      simp only [Cfg.barMove] at hb
      cases ho : k.bar? b with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases harr : o.arrive i { key, tx, arrives := false, txBound := tb } with
        | error why => simp [harr] at hb
        | ok o' =>
          simp only [harr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          have e := hth'
          rw [Cfg.get_upd_status (k := k.setBar o') hth, ite_eq_left rfl] at e
          cases e
          have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
            (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
            hview (noWait_bar hbo' hth' rfl)
          have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' hiw0 hview
          exact sync_bar_done (kd' := kd)
            ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
              { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB hA'
  | phase b n c =>
    rw [hviewI (by rw [hst]; rfl)] at ha
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_assoc_l ha
    obtain ⟨g₁, ⟨hho', hbo', hca'⟩, hix, hg1, hv, hA'⟩ := barGhost_bar_step (Post := Post)
      (Inv := barInv Inv (rg.view i) (kd i)) (Wt := barWt Wt (rg.view i) (kd i))
      (g := (g₀, bg)) (barObligation_of hob (rg.view i) (kd i) fun _ _ _ _ _ _ _ _ h' => h')
      ⟨hho, hbo⟩ hca hth hst hb hth' hA
    have hview : ∀ t, t ≠ i → g₁.2.view t = bg.view t := fun t ht => (Prod.mk.inj (hv t ht)).2
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        have e := hth'
        rw [Cfg.get_unblock k c hth, ite_eq_left rfl] at e
        cases e
        have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
          (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
          hview (noWait_bar hbo' hth' rfl)
        have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' (hmo.noWait hth (by rw [hst]; rfl)) hview
        exact sync_bar_done (kd' := kd)
          ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
            { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB hA'
      · split at hb
        · simp at hb
        · cases hb
  | drop b dk c =>
    rw [hviewI (by rw [hst]; rfl)] at ha
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_assoc_l ha
    obtain ⟨g₁, ⟨hho', hbo', hca'⟩, hix, hg1, hv, hA'⟩ := barGhost_bar_step (Post := Post)
      (Inv := barInv Inv (rg.view i) (kd i)) (Wt := barWt Wt (rg.view i) (kd i))
      (g := (g₀, bg)) (barObligation_of hob (rg.view i) (kd i) fun _ _ _ _ _ _ _ _ h' => h')
      ⟨hho, hbo⟩ hca hth hst hb hth' hA
    have hview : ∀ t, t ≠ i → g₁.2.view t = bg.view t := fun t ht => (Prod.mk.inj (hv t ht)).2
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      cases hd : o.drop i with
      | error why => simp [hd] at hb
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        have e : ((k.setBar o').unblock i th c).get i = some th' := hth'
        rw [show ((k.setBar o').unblock i th c).get i = some { th with status := .run c } from
          (Cfg.get_upd_status (k := k.setBar o') hth _ i).trans (ite_eq_left rfl)] at e
        cases e
        have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
          (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
          hview (noWait_bar hbo' hth' rfl)
        have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' (hmo.noWait hth (by rw [hst]; rfl)) hview
        exact sync_bar_done (kd' := kd)
          ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
            { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB hA'
  | test b sel f =>
    rw [hviewI (by rw [hst]; rfl)] at ha
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_assoc_l ha
    obtain ⟨g₁, ⟨hho', hbo', hca'⟩, hix, hg1, hv, hA'⟩ := barGhost_bar_step (Post := Post)
      (Inv := barInv Inv (rg.view i) (kd i)) (Wt := barWt Wt (rg.view i) (kd i))
      (g := (g₀, bg)) (barObligation_of hob (rg.view i) (kd i) fun _ _ _ _ _ _ _ _ h' => h')
      ⟨hho, hbo⟩ hca hth hst hb hth' hA
    have hview : ∀ t, t ≠ i → g₁.2.view t = bg.view t := fun t ht => (Prod.mk.inj (hv t ht)).2
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      have e := hth'
      rw [Cfg.get_unblock (k.setBar (o.observe sel)) _ hth, ite_eq_left rfl] at e
      cases e
      have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
        (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
        hview (noWait_bar hbo' hth' rfl)
      have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' (hmo.noWait hth (by rw [hst]; rfl)) hview
      exact sync_bar_done (kd' := kd)
        ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
          { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB hA'
  | free b c =>
    rw [hviewI (by rw [hst]; rfl)] at ha
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_assoc_l ha
    obtain ⟨g₁, ⟨hho', hbo', hca'⟩, hix, hg1, hv, hA'⟩ := barGhost_bar_step (Post := Post)
      (Inv := barInv Inv (rg.view i) (kd i)) (Wt := barWt Wt (rg.view i) (kd i))
      (g := (g₀, bg)) (barObligation_of hob (rg.view i) (kd i) fun _ _ _ _ _ _ _ _ h' => h')
      ⟨hho, hbo⟩ hca hth hst hb hth' hA
    have hview : ∀ t, t ≠ i → g₁.2.view t = bg.view t := fun t ht => (Prod.mk.inj (hv t ht)).2
    simp only [Cfg.barMove] at hb
    cases ho : k.bar? b with
    | none => simp [ho] at hb
    | some o =>
      simp only [ho] at hb
      split at hb
      · simp at hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      have e := hth'
      rw [Cfg.get_unblock (k.setBar { o with freed := true }) _ hth, ite_eq_left rfl] at e
      cases e
      have hfr := sync_bar_frame hbo hmo hco hth (by rw [hst]; rfl) hth' rfl
        (fun _ e => by cases e) (fun _ _ e => by cases e) hne rfl hkids hbo'
        hview (noWait_bar hbo' hth' rfl)
      have hmc' := sync_bar_carry hbo hmc hfr.1 hbo' (hmo.noWait hth (by rw [hst]; rfl)) hview
      exact sync_bar_done (kd' := kd)
        ⟨hho', { hbo' with }, hfr.1, kidsOk_of hko hth' hne (hko i th hth) (fun _ _ => rfl),
          { hfr.2 with }, { hca' with }, hmc'.1⟩ hmc'.2 hix hv (fun _ _ => rfl) h12 hB hA'
  | rdv q =>
    obtain ⟨a₁, a₂, h12, hA, hB⟩ := sep_swap_in ha
    have hbars : k'.bars = k.bars := Cfg.rdvMove_bars (show k.rdvMove i th q = _ from hb)
    have eB : barsHeld bg k' = barsHeld bg k :=
      barsHeld_congr hbars fun b _ => barHeld_congr rfl (Cfg.bar?_of_bars hbars b)
        fun _ _ => rfl
    have hB' : barsHeld bg k' a₂ := by rw [eB]; exact hB
    have hiw : th.status.barWait = none := by rw [hst]; rfl
    have hview : ∀ (g₁ : RdvG X Blk Loc Cell Info),
        (∀ j, j ≠ i → (g₁.1.perms j, g₁.2.1.view j, g₁.2.2 j) = (g₀.perms j, rg.view j, kd j)) →
          ∀ t, t ≠ i → g₁.2.1.view t = rg.view t :=
      fun _ hv t ht => (Prod.mk.inj (Prod.mk.inj (hv t ht)).2).1
    cases q with
    | new st f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, -, rfl⟩ := hb
      have hg : ∀ t, (k.createRdv i th st (f th.next) eo).get t = if t = i then
          some { th with kids := th.kids + 1, status := .run (f th.next) } else k.get t :=
        Cfg.get_upd_of (k := k) hth rfl
      have e := hth'
      rw [hg, ite_eq_left rfl] at e
      cases e
      obtain ⟨g₁, π, ⟨hho', hmo', hko'⟩, hix, hv, hA', hg₁, hfresh⟩ := rdvGhost_step_new
        (Inv := rdvInv Inv (bg.mview i)) (Wt := rdvWt Wt (bg.mview i)) (g := (g₀, rg, kd))
        ⟨hho, hmo, hko⟩ hth hst hA
      have hfr := sync_rdv_frame hbo hmo hco hth hiw hth' rfl (fun _ e => by cases e)
        (fun _ _ e => by cases e) hne hbars hkids hmo' (hview g₁ hv) (noWait_rdv hmo' hth' rfl)
        (noWait_rdv_pend hmo' hth' rfl)
      have hmc' : MeetCarryOk rc bg g₁.2.1 := by
        rw [hg₁]; exact hmc.create π i hfresh hmo.slot_protocol
      have hrs : RdvSlotStep rg g₁.2.1 i (.rdv (.new st f eo)) := by
        rw [hg₁]; exact RdvSlotStep.create _ hfresh
      exact sync_rdv_done ⟨hho', { hfr.1 with }, hmo', hko', { hfr.2 with }, { hca.of_bars hbars with }, hmc'⟩
        (by rw [hix]) hv (fun _ _ => rfl) h12 hB' hA' hrs
    | meet r key ms val dk f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hm : o.meet i key ms val with
        | error why => simp [hm] at hb
        | ok res =>
          obtain ⟨o', n⟩ := res
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          have e := hth'
          rw [Cfg.get_upd_status (k := k.setRdv o') hth, ite_eq_left rfl] at e
          cases e
          -- the request: the level rule across kinds, the entries `W` handed in, the meeting
          -- rule's assertion without them
          obtain ⟨c₁, c₂, hc, ⟨hcross, W, hWs, hWc, hWin, hR⟩, hH⟩ := hA
          have hiw0 := hmo.noWait hth (by rw [hst]; rfl)
          have hmv : bg.mview i = bg.view i := hmc.mview_eq hiw0
          obtain ⟨rg', π, p, j, ⟨hho', hmo', hko'⟩, hv, hA', hp, hs, hpj, hj, hij, hskip, hfj, hP,
              hSi, hS, hFG⟩ := rdvGhost_step_meet (Inv := rdvInv Inv ((bg.mview i).without W))
            (Wt := rdvWt Wt ((bg.mview i).without W)) (g := (g₀, rg, kd)) ⟨hho, hmo, hko⟩ hth hst
            ho hm ⟨c₁, c₂, hc, hR, hH⟩
          have hvi : rg.view i r i = some (π, p) := by
            rw [rview_of hp hs]; simp [RSlot.who, RSlot.pos]
          obtain ⟨hin, hatt⟩ := hWin π p j hvi hpj hj (π.mem_of_live hj hij) hskip
          have hWv : W.Sub (bg.view i) := fun b s y hy => by rw [← hmv]; exact hWs b s y hy
          have hWi : ∀ b s y, W b s = some y → ∃ m, bg.slot b s = some (.idle i m) := by
            intro b s y hy
            obtain ⟨πb, e⟩ := y
            obtain ⟨-, sg, hsg, hwho, hen⟩ := BarGhost.view_eq_some (hWv b s _ hy)
            cases sg with
            | idle t m => simp only [BarSlot.who] at hwho; rw [hwho] at hsg; exact ⟨m, hsg⟩
            | wait t m =>
              simp only [BarSlot.who] at hwho; rw [hwho] at hsg
              have := hbo.slot_waits b s i m hsg
              rw [Cfg.barWait_of_get hth, hst] at this; cases this
            | pend t m =>
              simp only [BarSlot.entry] at hen
              have := (hWc b s πb e hy).1; omega
          -- the level rule across kinds of `i`, waiting at meeting `j`, at its whole view
          have hcr : ∀ b s₁ n' (π' : BarProtocol Blk Loc Cell Info), bg.view i b s₁ = some (π', n') →
              π'.nextAt n' < π'.phases → π.level j < π'.level (π'.nextAt n') :=
            fun b s₁ n' π' hv' hn => hcross π p j hvi hpj hj (π.mem_of_live hj hij) hskip b s₁ π' n'
              (by show bg.mview i b s₁ = _; rw [hmv]; exact hv') hn
          have hfr := sync_rdv_frame hbo hmo hco hth hiw hth' rfl (fun _ e => by cases e)
            (fun _ _ e => by cases e) hne hbars hkids hmo' hv
            (fun r' j' w π₁ hs' hp' b s₁ n' π' hs₁ hp₁ hn' => by
              obtain ⟨rfl, rfl⟩ := wait_same hmo' hSi hs'
              rw [hP, hp] at hp'; cases hp'
              have := hcr b s₁ n' π' (by rw [BarGhost.view_of hp₁ hs₁]; simp [BarSlot.who, BarSlot.entry])
                (by rw [BarProtocol.nextAt_of_lt (by omega)]; exact hn')
              rwa [BarProtocol.nextAt_of_lt (by omega)] at this)
            (fun r' j' w π₁ hs' hp' b s₁ n' π' hs₁ hp₁ hn' => by
              obtain ⟨rfl, rfl⟩ := wait_same hmo' hSi hs'
              rw [hP, hp] at hp'; cases hp'
              have := hcr b s₁ (π'.phases + 2 + n') π'
                (by rw [BarGhost.view_of hp₁ hs₁]; simp [BarSlot.who, BarSlot.entry])
                (by rw [BarProtocol.nextAt_pend]; exact hn')
              rwa [BarProtocol.nextAt_pend] at this)
          have hbv : ∀ t, t ≠ i → (bg.mhandIn r j i W).mview t = bg.mview t :=
            fun t ht => BarGhost.mhandIn_mview_other hWs ht
          have hrs : RdvSlotStep rg rg' i (.rdv (.meet r key ms val dk f)) :=
            RdvSlotStep.of_own hP hp hS (by
              rw [hs, hSi]; exact ⟨rfl, ⟨key, ms, dk, f, rfl⟩, hpj, hj, hij, hskip⟩)
          cases hg : rg'.gat r j with
          | none =>
            -- the meeting stays open
            have hmc' := hmc.arrive hP hp hS hSi hiw0 hFG hfj hg hWv hWi hWc hin hatt
            refine sync_rdv_done (g₁ := (g₀, rg', kd)) (bg' := bg.mhandIn r j i W)
              ⟨hho', { hfr.1 with }, hmo', hko', { hfr.2 with }, { hca.of_bars hbars with }, hmc'⟩ rfl
              (fun j' hj' => by rw [hv j' hj']) hbv h12 hB' ?_ hrs
            rw [BarGhost.mhandIn_mview_self]
            exact hA'
          | some gr =>
            -- the arrival completes the meeting, which hands out its shares
            obtain ⟨o₀, -, hmok⟩ := hmo.object r π hp
            obtain ⟨o₁, -, hmok'⟩ := hmo'.object r π (by rw [hP]; exact hp)
            have hf' : rg'.fin r j = true := by
              have := hmok'.gatFin j; rw [hg] at this; exact this.symm
            have hwl := MeetOk.wait_of_complete hmok hmok' hj hfj hf' (fun t _ => by
              by_cases et : t = i
              · rw [et]; exact .inr ⟨val, hSi⟩
              · exact .inl (hS r t (fun e => et e.2)))
            obtain ⟨vals, hgv, hvals⟩ := hmok'.gatOf j gr hg
            have hw : ∀ t ∈ π.live j, rg'.slot r t = some (.wait j (vals t)) := fun t ht => by
              obtain ⟨v, hv'⟩ := hwl t ht
              rw [hv', hvals t v hv']
            have hmc' := hmc.arrive_complete hP hp hS hSi hiw0 hFG hfj hf' hg hj hgv hw hWv hWi
              hWc hin hatt
            obtain ⟨hsh, hGs⟩ := hmc.arrive_shares hp hfj hj hgv
              (fun t ht hti => by rw [← hS r t (fun e => hti e.2)]; exact hw t ht)
              (hvals i val hSi) hWv hWc hin
            -- each entry handed out was an idle slot of an attending member, which waits there
            have hold : ∀ u ∈ π.live j, ∀ b s y,
                rc.share π j gr ((bg.mhandIn r j i W).mcarried r j) u b s = some y →
                ∃ t m, t ∈ π.live j ∧ bg.slot b s = some (.idle t m) ∧ bg.protocol b = some y.1 ∧
                  (m = y.1.phases → y.1.moves = true) := by
              intro u hu b s y hy
              obtain ⟨-, t, ht, hvt, hle, hmvs⟩ := hGs u hu b s y hy
              obtain ⟨πb, e⟩ := y
              obtain ⟨hb, sg, hsg, hwho, hen⟩ := BarGhost.view_eq_some hvt
              obtain ⟨n₀, -, hrw⟩ := hmo'.slot_waits r t j (vals t) (hw t ht)
              cases sg with
              | idle t₁ m₁ =>
                simp only [BarSlot.who, BarSlot.entry] at hwho hen
                rw [hwho] at hsg
                exact ⟨t, m₁, ht, hsg, hb, fun em => hmvs (by rw [← hen, em])⟩
              | wait t₁ m₁ =>
                simp only [BarSlot.who] at hwho; rw [hwho] at hsg
                exact (wait_excl (hfr.1.slot_waits b s t m₁ hsg) hrw).elim
              | pend t₁ m₁ => simp only [BarSlot.entry] at hen; simp only at hle; omega
            have hbo₂ : BarsOk ((bg.mhandIn r j i W).reassign (π.live j)
                (rc.share π j gr ((bg.mhandIn r j i W).mcarried r j))) _ jn :=
              ({ hfr.1 with } : BarsOk (bg.mhandIn r j i W) _ jn).reassign
                (fun u hu b s y hy => by
                  obtain ⟨t, m, ht, hsl, -, -⟩ := hold u hu b s y hy
                  obtain ⟨n₀, -, hrw⟩ := hmo'.slot_waits r t j (vals t) (hw t ht)
                  exact ⟨t, m, hsl, (rdvWait_some hrw).1⟩)
                (fun u hu => by
                  obtain ⟨n₀, -, hrw⟩ := hmo'.slot_waits r u j (vals u) (hw u hu)
                  obtain ⟨hbw, th₁, hg, hd, hj⟩ := rdvWait_some hrw
                  exact ⟨hbw, th₁, hg, hd, fun u' f e => (hj u' f e).elim⟩)
                (fun u hu b s y πb o hy hb ho' hss => by
                  obtain ⟨t, m, -, hsl, hb', hmvs⟩ := hold u hu b s y hy
                  have hb₂ : bg.protocol b = some πb := hb
                  rw [hb₂] at hb'; cases hb'
                  obtain ⟨o₂, ho₂, hok₂⟩ := hfr.1.object b y.1 hb
                  rw [ho'] at ho₂; cases ho₂
                  rw [hok₂.exited_nil_of_idle hsl hss hmvs]
                  exact List.not_mem_nil)
            have hco₂ := crossOk_reassign ({ hfr.2 with } : CrossOk (bg.mhandIn r j i W) rg') hmo'
              (L := π.live j) (G := rc.share π j gr ((bg.mhandIn r j i W).mcarried r j)) (r := r)
              (j := j) (fun u hu b s y hy => by
                obtain ⟨t, m, ht, hsl, -, -⟩ := hold u hu b s y hy
                exact ⟨t, m, vals t, hsl, hw t ht⟩)
              (fun u hu => ⟨vals u, hw u hu⟩)
            have hT : ∀ u ∈ π.live j, ∀ b s y,
                rc.share π j gr ((bg.mhandIn r j i W).mcarried r j) u b s = some y →
                ((bg.mhandIn r j i W).mtransit b s).isSome := fun u hu b s y hy => by
              rw [(hGs u hu b s y hy).1]; rfl
            refine sync_rdv_done (g₁ := (g₀, rg', kd))
              (bg' := (bg.mhandIn r j i W).reassign (π.live j)
                (rc.share π j gr ((bg.mhandIn r j i W).mcarried r j)))
              ⟨hho', hbo₂, hmo', hko', hco₂,
                ({ hca.of_bars hbars with } : CarryOk cy (bg.mhandIn r j i W) _).reassign _ _, hmc'⟩ rfl
              (fun j' hj' => by rw [hv j' hj']) (fun t ht => by
                rw [BarGhost.reassign_mview hT]; exact hbv t ht) h12
              (by rw [barsHeld_reassign]; exact hB') ?_ hrs
            rw [BarGhost.reassign_mview hT, BarGhost.mhandIn_mview_self]
            exact hA'
    | gathered r n val f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hres : o.result n with
        | some gr =>
          simp only [hres, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          have e := hth'
          rw [Cfg.get_unblock k _ hth, ite_eq_left rfl] at e
          cases e
          obtain ⟨rg', π, j, ⟨hho', hmo', hko'⟩, hv, hvi, hA', hp, hs, hgat, hvals, hP, hSi, hS, hF,
              hG⟩ := rdvGhost_step_leave (Wt := rdvWt Wt (bg.mview i)) (g := (g₀, rg, kd))
            ⟨hho, hmo, hko⟩ hth hst ho hres hA
          have hfr := sync_rdv_frame hbo hmo hco hth hiw hth' rfl (fun _ e => by cases e)
            (fun _ _ e => by cases e) hne hbars hkids hmo' hv (noWait_rdv hmo' hth' rfl)
            (noWait_rdv_pend hmo' hth' rfl)
          obtain ⟨o₀, -, hmok⟩ := hmo.object r π hp
          have hl : i ∈ π.live j := hmok.waitLive i j val hs
          have hj : j < π.meetings := (hmok.waitMem i j val hs).1
          obtain ⟨vals, hgv, hvi'⟩ := hvals
          obtain ⟨hsh, hout⟩ := rc.share_spec hj hgv
            (fun t ht => (hmc.hand r π j gr hp hgat vals hgv t ht).1)
          have hmh : bg.mheld r j i = rc.share π j gr (bg.mcarried r j) i :=
            hmc.mheld_eq hbo.slot_protocol hp hs hl hgat
          have hGc : (rc.share π j gr (bg.mcarried r j) i).MCarried := fun b s πb e hy => by
            obtain ⟨t, ht, hWt⟩ := hsh.1 i hl b s _ hy
            exact (hmc.hand r π j gr hp hgat vals hgv t ht).2 b s πb e hWt
          have hmc' : MeetCarryOk rc (bg.mreveal r j i) rg' :=
            hmc.leave hbo.slot_protocol hP hS hs (fun j' v e => by rw [hSi] at e; cases e) hF hG
          have hrs : RdvSlotStep rg rg' i (.rdv (.gathered r n val f)) :=
            RdvSlotStep.of_own hP hp hS (by rw [hs, hSi]; exact ⟨rfl, rfl, n, val, f, rfl⟩)
          refine sync_rdv_done (g₁ := (g₀, rg', kd)) (bg' := bg.mreveal r j i)
            ⟨hho', { hfr.1 with }, hmo', hko', { hfr.2 with }, { hca.of_bars hbars with }, hmc'⟩ rfl
            (fun j' hj' => by rw [hv j' hj']) (fun t ht => BarGhost.mreveal_mview_other ht) h12 hB'
            ?_ hrs
          rw [BarGhost.mreveal_mview_self, hmh, hvi]
          obtain ⟨c₁, c₂, hc, hW, hR⟩ := hA'
          refine ⟨c₁, c₂, hc, hob.2 i x (g₀.perms i, bg.mview i, rg.view i, kd i) r n val f π j gr
            os s h c₁ ?_ ⟨vals, hgv, hvi'⟩ (bg.mcarried r j) _ (hout i hl) hGc hW, hR⟩
          show rg.view i r i = _
          rw [rview_of hp hs]; simp [RSlot.who, RSlot.pos]
        | none =>
          simp only [hres] at hb
          split at hb
          · simp at hb
          · cases hb
    | quit r dk c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hb
      cases ho : k.rdv? r with
      | none => simp [ho] at hb
      | some o =>
        simp only [ho] at hb
        cases hq : o.quit i with
        | error why => simp [hq] at hb
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, -, rfl⟩ := hb
          have e : ((k.setRdv o').unblock i th c).get i = some th' := hth'
          rw [show ((k.setRdv o').unblock i th c).get i = some { th with status := .run c } from
            (Cfg.get_upd_status (k := k.setRdv o') hth _ i).trans (ite_eq_left rfl)] at e
          cases e
          obtain ⟨rg', π, p, ⟨hho', hmo', hko'⟩, hv, hA', hp, hs, hqq, hP, hS, hN, hO, hK⟩ :=
            rdvGhost_step_quit (Inv := rdvInv Inv (bg.mview i)) (Wt := rdvWt Wt (bg.mview i))
              (g := (g₀, rg, kd)) ⟨hho, hmo, hko⟩ hth hst ho hq hA
          have hfr := sync_rdv_frame hbo hmo hco hth hiw hth' rfl (fun _ e => by cases e)
            (fun _ _ e => by cases e) hne hbars hkids hmo' hv (noWait_rdv hmo' hth' rfl)
            (noWait_rdv_pend hmo' hth' rfl)
          obtain ⟨o₀, -, hmok⟩ := hmo.object r π hp
          obtain ⟨o₁, -, hmok'⟩ := hmo'.object r π (by rw [hP]; exact hp)
          rw [hS, hN] at hmok'
          have hmc' : MeetCarryOk rc bg rg' := hmc.quit hP
            (fun r' t e => by
              by_cases er : r' = r
              · rw [er, hS]; exact RSlot.upd_ne _ _ (fun et => e ⟨er, et⟩)
              · rw [(hO r' er).1])
            (fun j' v e => by rw [hS, RSlot.upd_same] at e; cases e)
            (fun j' v e => by rw [hs] at e; cases e)
            (fun r' j' e => ⟨by rw [(hO r' e).2.1], by rw [(hO r' e).2.2]⟩)
            (fun j' g' hg' => by
              have hf : rg.fin r j' = true := by
                have := hmok.gatFin j'; rw [hg'] at this; exact this.symm
              rw [(hK j' hf).2]; exact hg')
            (fun j' hf => by
              cases e : rg.fin r j' with
              | false => rfl
              | true => rw [(hK j' e).1] at hf; cases hf)
            (fun π' j' g' hp' hg' hg => by
              rw [hp] at hp'; cases hp'
              obtain ⟨h1, h2, h3, h4⟩ := MeetOk.quit_complete hmok hs hqq hmok' hg' hg
              exact ⟨h1, fun e => h3 (by rw [e]; exact h2), h4⟩)
          have hSo : ∀ r' t, ¬(r' = r ∧ t = i) → rg'.slot r' t = rg.slot r' t := fun r' t e => by
            by_cases er : r' = r
            · rw [er, hS]; exact RSlot.upd_ne _ _ (fun et => e ⟨er, et⟩)
            · rw [(hO r' er).1]
          have hrs : RdvSlotStep rg rg' i (.rdv (.quit r dk c)) :=
            RdvSlotStep.of_own hP hp hSo (by
              rw [hs, hS, RSlot.upd_same]; exact ⟨rfl, hqq, dk, c, rfl⟩)
          exact sync_rdv_done (g₁ := (g₀, rg', kd))
            ⟨hho', { hfr.1 with }, hmo', hko', { hfr.2 with }, { hca.of_bars hbars with }, hmc'⟩ rfl
            (fun j' hj' => by rw [hv j' hj']) (fun _ _ => rfl) h12 hB' hA' hrs

/-- **The requests' moves**: the answer to thread `i`'s barrier or rendezvous request keeps the
agreement, at a ghost state that keeps the indices and the others' views; the thread's request
assertion beside what the component holds becomes its assertion at its new status beside what it
holds after. A meeting arrival hands in its entries `W` (`BarGhost.mhandIn`), and one that
completes the meeting hands out the shares (`BarGhost.reassign`); a leave reveals the leaver's
share (`BarGhost.mreveal`). -/
theorem syncGhost_bar_step
    {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : syncObligation cy rc Inv Wt) {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    (hok : SyncOkJ cy g k rc jn) (_hjd : JoinedDone k) (_hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    {th' : Thr σ μ E C R} (hth' : k'.get i = some th') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (syncRequestAssn cy.carryIn rc.meetIn Inv Wt i x (g.view i) r os s h ∗ syncHeld g k) a) :
    ∃ g' : SyncG X Blk Loc Cell Info, SyncOkJ cy g' k' rc jn ∧ g'.1.ix = g.1.ix ∧ g'.1.hold = g.1.hold ∧
      (∀ j, j ≠ i → g'.view j = g.view j) ∧
      (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
          (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x (g'.view i) th'.status os s h ∗
        syncHeld g' k') a := by
  obtain ⟨g', h₁, h₂, h₂', h₃, h₄, -⟩ :=
    syncGhost_bar_step_slots (Post := Post) hob hok _hjd _hids hth hst hb hth' ha
  exact ⟨g', h₁, h₂, h₂', h₃, h₄⟩

/-- **No barrier or rendezvous fault from a request assertion.** Provisional: the parameter `jn` and
the premise `hjn` (CONTRIBUTING, "Stability tiers"); the default needs neither. -/
theorem syncGhost_bar_fault
    {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} {b : Tid} {why : BarFail} {os : Orc} {s : σ} {h : List E}
    (hok : SyncOkJ cy g k rc jn) (_hjd : JoinedDone k) (_hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (ha : ∃ a, syncRequestAssn cy.carryIn rc.meetIn Inv Wt i (g.1.ix i) (g.view i) r os s h a)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.error (.bar b why), k')))
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    False := by
  obtain ⟨hho, hbo, hmo, -, hco, -, hmc⟩ := hok
  have hns : k.stuck = true → ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid)
      (n : Nat) (c : C) (th : Thr σ μ E C R), g.2.1.protocol b = some π → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False :=
    fun hs b π o t n c th hb' =>
      (sync_no_stuck hbo hmo hco hs (π.level n) hjn).1 b π o t n c th hb' rfl
  -- a thread at a barrier request holds no entry in transit
  have hgv : th.status.rdvWait = none →
      g.view i = (g.1.perms i, g.2.1.view i, g.2.2.1.view i, g.2.2.2 i) := fun hw => by
    show (g.1.perms i, g.2.1.mview i, g.2.2.1.view i, g.2.2.2 i) = _
    rw [hmc.mview_eq (hmo.noWait hth hw)]
  cases r with
  | new n st f eo => simp [Cfg.barMove] at hb
  | arrive b key c opt =>
    rw [hgv (by rw [hst]; rfl)] at ha
    obtain ⟨a, ha⟩ := ha
    exact barGhost_bar_fault_of (cy := cy) (Inv := barInv Inv (g.2.2.1.view i) (g.2.2.2 i))
      (Wt := barWt Wt (g.2.2.1.view i) (g.2.2.2 i)) (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hns hth hst
      ⟨a, ha.2⟩ hb
  | phase b n c =>
    rw [hgv (by rw [hst]; rfl)] at ha
    exact barGhost_bar_fault_of (cy := cy) (Inv := barInv Inv (g.2.2.1.view i) (g.2.2.2 i))
      (Wt := barWt Wt (g.2.2.1.view i) (g.2.2.2 i)) (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hns hth hst
      ha hb
  | drop b dk c =>
    rw [hgv (by rw [hst]; rfl)] at ha
    exact barGhost_bar_fault_of (cy := cy) (Inv := barInv Inv (g.2.2.1.view i) (g.2.2.2 i))
      (Wt := barWt Wt (g.2.2.1.view i) (g.2.2.2 i)) (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hns hth hst
      ha hb
  | test b sel f =>
    rw [hgv (by rw [hst]; rfl)] at ha
    exact barGhost_bar_fault_of (cy := cy) (Inv := barInv Inv (g.2.2.1.view i) (g.2.2.2 i))
      (Wt := barWt Wt (g.2.2.1.view i) (g.2.2.2 i)) (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hns hth hst
      ha hb
  | free b c =>
    rw [hgv (by rw [hst]; rfl)] at ha
    exact barGhost_bar_fault_of (cy := cy) (Inv := barInv Inv (g.2.2.1.view i) (g.2.2.2 i))
      (Wt := barWt Wt (g.2.2.1.view i) (g.2.2.2 i)) (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hns hth hst
      ha hb
  | rdv q =>
    cases q with
    | meet r' key ms val dk f =>
      obtain ⟨a, -, W, -, -, -, hR⟩ := ha
      exact rdvGhost_bar_fault_of (Inv := rdvInv Inv ((g.2.1.mview i).without W))
        (Wt := rdvWt Wt ((g.2.1.mview i).without W)) (g := (g.1, g.2.2.1, g.2.2.2)) (os := os)
        (s := s) (h := h) hmo (sync_rdv_live hbo hmo hco hjn) hth hst ⟨a, hR⟩ hb
    | new st f eo =>
      exact rdvGhost_bar_fault_of (Inv := rdvInv Inv (g.2.1.mview i))
        (Wt := rdvWt Wt (g.2.1.mview i)) (g := (g.1, g.2.2.1, g.2.2.2)) (os := os) (s := s)
        (h := h) hmo (sync_rdv_live hbo hmo hco hjn) hth hst ha hb
    | gathered r' n val f =>
      exact rdvGhost_bar_fault_of (Inv := rdvInv Inv (g.2.1.mview i))
        (Wt := rdvWt Wt (g.2.1.mview i)) (g := (g.1, g.2.2.1, g.2.2.2)) (os := os) (s := s)
        (h := h) hmo (sync_rdv_live hbo hmo hco hjn) hth hst ha hb
    | quit r' dk c =>
      exact rdvGhost_bar_fault_of (Inv := rdvInv Inv (g.2.1.mview i))
        (Wt := rdvWt Wt (g.2.1.mview i)) (g := (g.1, g.2.2.1, g.2.2.2)) (os := os) (s := s)
        (h := h) hmo (sync_rdv_live hbo hmo hco hjn) hth hst ha hb

end FVM.Concurrency
