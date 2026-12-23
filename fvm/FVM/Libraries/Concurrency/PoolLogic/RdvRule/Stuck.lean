import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Defs

/-!
# The meeting rule excludes a stuck pool at a meeting

A pool agreeing with the rendezvous's ghost state (`MeetsOk`), where no thread waits for a
barrier's phase (`Cfg.NoPhaseWait`), is not stuck while a thread waits for a meeting that has not
completed (`MeetsOk.no_stuck`): the meeting has a member that has neither arrived nor quit (one
that does not attend it has yet to quit), whose slot, not past the meeting, is held by a thread
that is running, waiting on a condition or making a request (each able to move), or
waiting for an earlier meeting of the same rendezvous, of a level at most the meeting's (levels
never decrease along a member's meetings, `RdvProtocol.level_mono`), or for a meeting of a lower
level (the level rule: the slot is above that level). By induction on the level, then on the
meeting, the chain ends at a thread that can move.

One level of that induction stands alone (`MeetsOk.no_stuck_level`): it takes the lower levels and
the holders of this level's slots waiting at a barrier's phase as hypotheses, so a component that
covers barriers too, whose invariant admits phase waits, interleaves it with the barriers' levels.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {Blk Loc Cell Info : Type} {σ μ E C R : Type} {jn : Tid → Tid → Prop}

/-- A status waiting for meeting `n` of rendezvous `r` with payload `v` is a wait for it. -/
private theorem rdvWait_status {st : Status μ C R} {r : Tid} {n : Nat} {v : List Nat}
    (h : st.rdvWait = some (r, n, v)) : ∃ f, st = .blocked (.bar (.rdv (.gathered r n v f))) := by
  unfold Status.rdvWait at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- A thread waiting for meeting `n` of rendezvous `r` exists and waits for it. -/
private theorem cfg_rdvWait_some {k : Cfg σ μ E C R} {t r : Tid} {n : Nat} {v : List Nat}
    (h : k.rdvWait t = some (r, n, v)) :
    ∃ th f, k.get t = some th ∧ th.status = .blocked (.bar (.rdv (.gathered r n v f))) := by
  unfold Cfg.rdvWait at h
  cases hg : k.get t with
  | none => rw [hg] at h; cases h
  | some th =>
    rw [hg] at h
    obtain ⟨f, hf⟩ := rdvWait_status (show th.status.rdvWait = some (r, n, v) from h)
    exact ⟨th, f, rfl, hf⟩

/-- **One level of the waiting chain at a meeting**: in a stuck pool agreeing with the ghost state,
no slot waits at a meeting of level `L` that has not completed, provided none waits at a meeting of
a lower level (`hlow`) and no holder of an idle slot listed at a meeting of level `L` ahead of it
waits for a barrier's phase (`hphase`). Provisional: the parameter `jn` and the premise `hjn`
(CONTRIBUTING, "Stability tiers"); the default needs neither. By induction on the meeting: the
meeting has a member that has neither arrived nor quit, waiting at an earlier meeting of the same
rendezvous (of a level at most `L`, `RdvProtocol.level_mono`), or held by a thread that can move,
waits at a phase, or waits at a meeting of a lower level (the level rule). A holder blocked on a
join `jn` admits is no exception: that join cannot move in a stuck pool, so the thread it waits for
can (`hjn`), and none can. -/
theorem MeetsOk.no_stuck_level {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) (hstuck : k.stuck = true) (L : Nat)
    (hlow : ∀ (r : Tid) (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (j : Nat) (v : List Nat),
      rg.protocol r = some π → π.level j < L → rg.slot r t = some (.wait j v) →
        rg.fin r j = false → False)
    (hphase : ∀ (u : Tid) (th : Thr σ μ E C R) (b : Tid) (m : Nat) (c : C) (r t : Tid) (p : Nat)
      (π : RdvProtocol Blk Loc Cell Info) (j : Nat), k.get u = some th →
      th.status = .blocked (.bar (.phase b m c)) → rg.slot r t = some (.idle u p) →
      rg.protocol r = some π → p ≤ j → j < π.meetings → t ∈ π.mem j → π.level j = L → False)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    ∀ (r : Tid) (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (j : Nat) (v : List Nat),
      rg.protocol r = some π → π.level j = L → rg.slot r t = some (.wait j v) →
        rg.fin r j = false → False := by
  intro r π t j v hr hlv hs hf
  have hlive := (Cfg.stuck_iff k).1 hstuck
  obtain ⟨o, ho, hok⟩ := h.object r π hr
  -- a thread waiting for a meeting with a result can move
  have done : ∀ u r' n' v' o', k.rdvWait u = some (r', n', v') → k.rdv? r' = some o' →
      (o'.result n').isSome = true → False := fun u r' n' v' o' hw ho' hres => by
    obtain ⟨th, f, hth, hst⟩ := cfg_rdvWait_some hw
    have := hlive u th hth
    rw [hst] at this; simp [Cfg.live, ho', hres] at this
  induction j using Nat.strongRecOn generalizing t v with
  | ind j ihj =>
  obtain ⟨hj, -⟩ := hok.waitMem t j v hs
  obtain ⟨n, hn, -⟩ := hok.waitAt t j v hs
  obtain ⟨t', ht', hsn, hne⟩ := hok.notAll j n hn hf
  cases e : rg.slot r t' with
  | none => exact hsn e
  | some sg =>
    cases sg with
    | wait j' v' =>
      rcases Nat.lt_trichotomy j' j with hlt | heq | hgt
      · cases hf' : rg.fin r j' with
        | false =>
          have hle : π.level j' ≤ π.level j :=
            π.level_mono t' j' j (Nat.le_of_lt hlt) hj (hok.waitMem t' j' v' e).2 ht'
          rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
          · exact hlow r π t' j' v' hr (by omega) e hf'
          · exact ihj j' hlt t' v' (by omega) e hf'
        | true =>
          obtain ⟨n', hn', hw'⟩ := h.slot_waits r t' j' v' e
          exact done t' r n' v' o hw' ho (hok.result_isSome hn' hf')
      · subst heq; exact hne v' e
      · rw [hok.passed t' j hj ht' (by rw [e]; exact hgt)] at hf; cases hf
    | idle u p =>
      by_cases hp : j < p
      · rw [hok.passed t' j hj ht' (by rw [e]; exact hp)] at hf; cases hf
      have hah : π.ahead t' p := ⟨j, by omega, hj, ht'⟩
      have hpj : p ≤ j := by omega
      obtain ⟨th, hth, hd, hjo⟩ := h.active r t' u p π hr e hah
      have hl := hlive u th hth
      cases hst : th.status with
      | run c => rw [hst] at hl; simp [Cfg.live] at hl
      | done v => exact hd v hst
      | blocked w =>
        cases w with
        | join u' f =>
          -- a join `jn` admits cannot move, so the thread it waits for can
          have hw : k.joinWakes u' = false := by rw [hst] at hl; simpa [Cfg.live] using hl
          obtain ⟨thv, hthv, hlv'⟩ := hjn u u' (hjo u' f hst) hw
          rw [hlive u' thv hthv] at hlv'; cases hlv'
        | cond q c => rw [hst] at hl; simp [Cfg.live] at hl
        | detach u' c => rw [hst] at hl; simp [Cfg.live] at hl
        | bar q =>
          cases q with
          | phase b m c => exact hphase u th b m c r t' p π j hth hst e hr hpj hj ht' hlv
          | new => rw [hst] at hl; simp [Cfg.live] at hl
          | arrive => rw [hst] at hl; simp [Cfg.live] at hl
          | drop => rw [hst] at hl; simp [Cfg.live] at hl
          | test => rw [hst] at hl; simp [Cfg.live] at hl
          | free => rw [hst] at hl; simp [Cfg.live] at hl
          | rdv q =>
            cases q with
            | gathered r' n' w' f =>
              have hw : k.rdvWait u = some (r', n', w') := by
                simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
              obtain ⟨j'', hs'', hn''⟩ := h.waits u r' n' w' hw
              obtain ⟨π', hr'⟩ := Option.isSome_iff_exists.1 (h.slot_protocol r' u _ hs'')
              obtain ⟨o', ho', hok'⟩ := h.object r' π' hr'
              have hlv' := h.level r' u j'' w' π' r t' p π hs'' hr' e hr j hpj hj ht'
              cases hf'' : rg.fin r' j'' with
              | false => exact hlow r' π' u j'' w' hr' (by omega) hs'' hf''
              | true => exact done u r' n' w' o' hw ho' (hok'.result_isSome hn'' hf'')
            | new => rw [hst] at hl; simp [Cfg.live] at hl
            | meet => rw [hst] at hl; simp [Cfg.live] at hl
            | quit => rw [hst] at hl; simp [Cfg.live] at hl

/-- **No stuck pool at a meeting**: a pool agreeing with the ghost state, where no thread waits for
a barrier's phase, with a thread waiting for a meeting of rendezvous `r` that has no result, is not
stuck. Provisional: the parameter `jn` and the premise `hjn` (CONTRIBUTING, "Stability tiers"); the
default needs neither. By strong induction on the level of the meeting, over
`MeetsOk.no_stuck_level`. -/
theorem MeetsOk.no_stuck {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : MeetsOk rg k jn) (hph : k.NoPhaseWait) {i r : Tid} {n : Nat} {v : List Nat} {o : Rdv}
    (hw : k.rdvWait i = some (r, n, v)) (ho : k.rdv? r = some o) (hres : o.result n = none)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    k.stuck = false := by
  cases hk : k.stuck with
  | false => rfl
  | true =>
    exfalso
    have hall : ∀ (L : Nat) (r : Tid) (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (j : Nat)
        (v : List Nat), rg.protocol r = some π → π.level j = L → rg.slot r t = some (.wait j v) →
          rg.fin r j = false → False := by
      intro L
      induction L using Nat.strongRecOn with
      | ind L ih =>
        refine h.no_stuck_level hk L
          (fun r π t j v hr hlt hs hf => ih (π.level j) hlt r π t j v hr rfl hs hf) ?_ hjn
        intro u th b m c _ _ _ _ _ hth hst _ _ _ _ _ _
        have := hph u
        rw [Cfg.barWait_of_get hth, hst] at this; cases this
    obtain ⟨j, hs, hn⟩ := h.waits i r n v hw
    obtain ⟨π, hr⟩ := Option.isSome_iff_exists.1 (h.slot_protocol r i _ hs)
    obtain ⟨o', ho', hok⟩ := h.object r π hr
    rw [ho] at ho'; cases ho'
    cases hf : rg.fin r j with
    | false => exact hall (π.level j) r π i j v hr rfl hs hf
    | true => have := hok.result_isSome hn hf; rw [hres] at this; cases this

end FVM.Concurrency
