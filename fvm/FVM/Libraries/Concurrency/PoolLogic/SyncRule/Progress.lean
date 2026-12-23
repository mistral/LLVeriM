import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Moves

/-!
# Progress at the levels: threads that spin on a phase instead of waiting for it

Provisional: a thread may wait for a barrier's phase without blocking: it arrives without waiting,
then tests the phase again and again until a test finds it completed, running on in between. Such a
thread **spins** (`SpinsAt`): it waits for no phase and no meeting, but it cannot get past the open
phase of a barrier until the phase completes. A pool where every thread that can move spins is not
stuck (each spinner can move), yet no thread makes progress unless some spinner's phase completes.
This module gives the argument of `sync_no_stuck` for such a pool, the spinners counted as waiters
at their phase: the chain of threads each waiting or spinning for the next decreases in level, and
ends at a thread that can move and does not spin. So if every thread that can move spins, keeping
the level rule of a thread waiting at its phase, no thread can move (`sync_progress`), and none is
ready to (`sync_progress_ready`): a pool with a thread ready to move has one that can move and
does not spin (`exists_live_not_spinning`), and one ready to move that does not spin when no thread
waits on a condition (`exists_ready_not_spinning`). That gives the fair measure rule's premise
that a helper exists (`hhelp` of `fairEnd_of_helper_wf`, `Pool.FairMeasure`), not the helper: a
thread ready and not spinning is one at a ghost state that the pool invariant gives only as
existing, so a termination proof defines its helpers on the configuration, and its rank, the
helper's distance and the premises on the moves (`hself`, `hother`) stay that proof's.

A spinner's level rule is a hypothesis (`SpinsAt.level`, `SpinsAt.level_pend`, `SpinsAt.cross`),
as for a waiting thread it is the invariant's (`BarsOk.level`, `BarsOk.level_pend`,
`CrossOk.bar`): its barrier entries whose phases are not over, but what it tests the phase with
(its slot pending at the phase, its observer right at the phase), are of a higher level at their
next phase, and its rendezvous slots are above the phase's level. A thread that arrives without
waiting is bound by no level rule at its arrival (the phase rule's), so the specification that
makes a thread spin provides it, from the thread's view at its test. A spinner holds one of the two
(`SpinsAt.holds`); which one it tests with is not read. For an observer right that carries a phase
(`BarProtocol.obsGate`), the phase rule's test gives the barrier fields: the level rule at the
right, which the test asks, and the right's phase, which no other thread's move laps
(`SpinsAt.of_obs`); the rendezvous field stays the specification's.

Holds:
* **One level** of the barriers' chain (`BarsOk.progress_level`) and of the meetings' chain
  (`MeetsOk.progress_level`), as `BarsOk.no_stuck_level` and `MeetsOk.no_stuck_level` without a
  stuck pool: a thread that can move is a spinner, at a lower level than the slot it holds there,
  by its level rule. The barriers' step concludes on every open phase that is not full, whether or
  not a thread waits at it.
* **Every level** (`sync_progress_level`): no open phase of a barrier that is not full and no
  meeting without a result, by strong induction on the level, as `sync_no_stuck`.
* **Progress** (`sync_progress`, `sync_progress_ready`, `exists_live_not_spinning`,
  `exists_ready_not_spinning`).
* **A thread that tests spins**, at a phase that has not completed: through its pending slot, its
  level rule a hypothesis (`SpinsAt.of_pend`); through an observer right that carries a phase
  (`SpinsAt.of_obs`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

variable {jn : Tid → Tid → Prop}

/-- **Thread `t` spins at phase `n` of barrier `b`**, at the barriers' ghost state `bg`, the
rendezvous's `rg` and configuration `k`: it waits for no phase and no meeting (it runs, or makes a
request that does not wait, such as a test); phase `n` is the barrier's open phase, before the
last, and not full; and the thread keeps the level rule of a thread waiting at that phase: each
barrier entry it holds whose phases are not over, but what it may test phase `n` with (a slot of
`b` pending at `n`, an observer right of `b` at `n`), is of a higher level at its next phase, and
each rendezvous slot it holds is above the phase's level. It holds one of the two entries it may
test with (`holds`); which one it tests with is not read. -/
structure SpinsAt (bg : BarGhost Blk Loc Cell Info) (rg : RdvGhost Blk Loc Cell Info)
    (k : Cfg σ μ E C R) (t b : Tid) (n : Nat) : Prop where
  /-- it waits for no phase -/
  noPhase : k.barWait t = none
  /-- it waits for no meeting -/
  noMeet : k.rdvWait t = none
  /-- the phase is the barrier's open phase, before the last, and not full -/
  isOpen : ∃ π o, bg.protocol b = some π ∧ k.bar? b = some o ∧ o.phase = n ∧ n < π.phases ∧
    o.full = false
  /-- its idle entries whose phases are not over, but its observer rights of `b` at `n`, are of a
  higher level -/
  level : ∀ π b' s' n' π', bg.protocol b = some π → bg.slot b' s' = some (.idle t n') →
    ¬ (b' = b ∧ n' = n ∧ ∃ c, s' = π.oIdx c) → bg.protocol b' = some π' → n' < π'.phases →
      π.level n < π'.level n'
  /-- its pending slots, but those of `b` pending at `n`, are of a higher level at their next
  phase, when it is not over -/
  level_pend : ∀ π b' s' n' π', bg.protocol b = some π → bg.slot b' s' = some (.pend t n') →
    ¬ (b' = b ∧ n' = n) → bg.protocol b' = some π' → n' + 1 < π'.phases →
      π.level n < π'.level (n' + 1)
  /-- its rendezvous slots are above the phase's level -/
  cross : ∀ π r t' p π', bg.protocol b = some π → rg.slot r t' = some (.idle t p) →
    rg.protocol r = some π' → π'.above t' p (π.level n)
  /-- it holds what it tests the phase with: a slot of `b` pending at `n`, or an observer right of
  `b` at `n` -/
  holds : ∃ π, bg.protocol b = some π ∧ ((∃ s, bg.slot b s = some (.pend t n)) ∨
    ∃ c, c < π.observers ∧ bg.slot b (π.oIdx c) = some (.idle t n))

/-- **A slot waiting at a phase that has not completed waits at the open phase**, before the last,
which is not full. -/
theorem BarsOk.wait_open {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : BarsOk bg k jn) {b t : Tid} {s n : Nat} {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    (hb : bg.protocol b = some π) (ho : k.bar? b = some o) (hs : bg.slot b s = some (.wait t n))
    (hn : ¬ n < o.phase) : o.phase = n ∧ n < π.phases ∧ o.full = false := by
  obtain ⟨o₀, ho₀, hok⟩ := h.object b π hb
  rw [ho] at ho₀; cases ho₀
  have hsok := hok.slot s (hok.wait_lt hs)
  rw [hs] at hsok
  obtain ⟨hnp, hn2⟩ := hsok
  refine ⟨by omega, hnp, ?_⟩
  cases e : o.full
  · rfl
  · have := hok.full e s (hok.wait_lt hs); rw [hs] at this; cases this

/-- **A slot pending at a phase that has not completed is pending at the open phase**, before the
last, which is not full: with its level rule, its holder spins there (`SpinsAt.isOpen`). -/
theorem BarsOk.pend_open {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : BarsOk bg k jn) {b t : Tid} {s n : Nat} {π : BarProtocol Blk Loc Cell Info} {o : Bar}
    (hb : bg.protocol b = some π) (ho : k.bar? b = some o) (hs : bg.slot b s = some (.pend t n))
    (hn : ¬ n < o.phase) : o.phase = n ∧ n < π.phases ∧ o.full = false := by
  obtain ⟨o₀, ho₀, hok⟩ := h.object b π hb
  rw [ho] at ho₀; cases ho₀
  have hsok := hok.slot s (hok.pend_lt hs)
  rw [hs] at hsok
  obtain ⟨hnp, hn2⟩ := hsok
  refine ⟨by omega, hnp, ?_⟩
  cases e : o.full
  · rfl
  · have := hok.full e s (hok.pend_lt hs); rw [hs] at this; cases this

/-! ## One level of the barriers' chain -/

/-- **One level of the barriers' chain, with spinners**: no open phase of level `L` before the last
is not full, in a pool where every thread that can move spins (`hspin`), none at a thread whose
join a holder may wait on (`hq`), given that no thread waits for, or spins at, a phase of a lower
level (`hlow`, `hslow`), and that no holder of a slot of level `L` next waits for a meeting
(`hmeet`). As `BarsOk.no_stuck_level`: the phase has a slot that has not arrived or a completion
right unspent, whose holder is neither finished nor blocked on a join `jn` does not admit; it can
move, so it spins, at a lower level by its level rule, or it waits for a phase of a lower level or
for a meeting. A thread that waits at a completed phase can move, so it spins, and spinners wait
for no phase. -/
theorem BarsOk.progress_level {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (h : BarsOk bg k jn) (L : Nat)
    (hspin : ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n)
    (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n)
    (hlow : ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid) (n : Nat) (c : C)
      (th : Thr σ μ E C R), bg.protocol b = some π → π.level n < L → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False)
    (hslow : ∀ u b n (π : BarProtocol Blk Loc Cell Info), SpinsAt bg rg k u b n →
      bg.protocol b = some π → π.level n < L → False)
    (hmeet : ∀ (u : Tid) (th : Thr σ μ E C R) (r : Tid) (n : Nat) (v : List Nat)
      (f : Gather → C) (b : Tid) (s m : Nat) (π : BarProtocol Blk Loc Cell Info),
      k.get u = some th → k.live th.status = false →
      th.status = .blocked (.bar (.rdv (.gathered r n v f))) →
      (bg.slot b s = some (.idle u m) ∨ ∃ m', bg.slot b s = some (.pend u m') ∧ m' + 1 = m) →
      bg.protocol b = some π → m < π.phases → π.level m = L → False)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar), bg.protocol b = some π →
      k.bar? b = some o → o.phase < π.phases → o.full = false → π.level o.phase = L → False := by
  intro b π o hb ho hnp hnf hL
  obtain ⟨o₀, ho₀, hok⟩ := h.object b π hb
  rw [ho] at ho₀; cases ho₀
  -- a slot that has not arrived at the phase waits at the one before, is idle at it, or is
  -- pending at the one before
  have hslot : ∀ s', s' < π.slots → BarSlot.waitAt o.phase (bg.slot b s') = false →
      ∃ sg, bg.slot b s' = some sg ∧
        ((∃ u m, sg = .wait u m ∧ m < o.phase) ∨
          (∃ u, sg = .idle u o.phase ∧ s' < π.slots + 2 * π.rights) ∨
          ∃ u m, sg = .pend u m ∧ m + 1 = o.phase) := by
    intro s' hs' hw'
    have hsok' := hok.slot s' hs'
    cases e : bg.slot b s' with
    | none => rw [e] at hsok'; exact absurd hsok' (Nat.not_le.2 hnp)
    | some sg =>
      rw [e] at hsok' hw'
      refine ⟨sg, rfl, ?_⟩
      cases sg with
      | wait u m =>
        have hm : m ≠ o.phase := by simpa [BarSlot.waitAt] using hw'
        exact .inl ⟨u, m, rfl, by have := hsok'.2; omega⟩
      | idle u m => exact .inr (.inl ⟨u, by rw [hsok'.1], by omega⟩)
      | pend u m =>
        have hm : m ≠ o.phase := by simpa [BarSlot.waitAt] using hw'
        exact .inr (.inr ⟨u, m, rfl, by have := hsok'.2; omega⟩)
  -- the phase is not complete: a slot has not arrived, or, its arrivals all in, the pending
  -- count is not `0`, so a completion right is unspent, idle at the phase, or lent to a slot
  -- pending at the phase before
  obtain ⟨s', sg, e, hsg⟩ : ∃ s' sg, bg.slot b s' = some sg ∧
      ((∃ u m, sg = .wait u m ∧ m < o.phase) ∨
        (∃ u, sg = .idle u o.phase ∧ s' < π.slots + 2 * π.rights) ∨
        ∃ u m, sg = .pend u m ∧ m + 1 = o.phase) := by
    by_cases htx : o.tx = 0
    · have hlt : (List.range π.slots).countP (fun s => BarSlot.waitAt o.phase (bg.slot b s)) +
          (List.range π.slots).countP (fun s => (bg.slot b s).isNone) <
              (List.range π.slots).length := by
        rw [← hok.arrived, ← hok.exited, List.length_range, ← hok.expected]
        simp only [Bar.full_of_need hok.need htx, hok.late, Nat.add_zero, decide_eq_false_iff_not,
          Nat.not_le] at hnf
        exact hnf
      obtain ⟨s', hs'mem, hw', -⟩ := exists_of_countP hlt
      obtain ⟨sg, e, hsg⟩ := hslot s' (List.mem_range.1 hs'mem) hw'
      exact ⟨s', sg, e, hsg⟩
    · by_cases hall : ∀ s, s < π.slots → BarSlot.waitAt o.phase (bg.slot b s) = true
      · obtain ⟨c, hc, hne⟩ : ∃ c, c < π.rights ∧
            (bg.slot b (π.rIdx o.phase c) ≠ none ∨ π.lent o (bg.slot b) c = true) :=
          Classical.byContradiction fun hno => htx (by
            rw [hok.tx, BarProtocol.raised_of_all hall, BarProtocol.spent_of_all hnp
              (fun c hc => Classical.byContradiction fun h' => hno ⟨c, hc, .inl h'⟩)
              (fun c hc => by
                cases e : π.lent o (bg.slot b) c
                · rfl
                · exact absurd ⟨c, hc, .inr e⟩ hno), π.balanced]
            simp)
        rcases hne with hne | hl
        · rcases hok.rights c hc with e | ⟨u, e⟩
          · exact absurd e hne
          · exact ⟨π.rIdx o.phase c, _, e, .inr (.inl ⟨u, rfl, π.rIdx_lt _ hc⟩)⟩
        · obtain ⟨u, m, e, hm⟩ := BarProtocol.pend_of_lent hl
          exact ⟨π.owner c, _, e, .inr (.inr ⟨u, m, rfl, hm⟩)⟩
      · obtain ⟨s', hs', hw'⟩ :
            ∃ s', s' < π.slots ∧ BarSlot.waitAt o.phase (bg.slot b s') = false :=
          Classical.byContradiction fun hno => hall fun s hs => by
            cases hw : BarSlot.waitAt o.phase (bg.slot b s)
            · exact absurd ⟨s, hs, hw⟩ hno
            · rfl
        obtain ⟨sg, e, hsg⟩ := hslot s' hs' hw'
        exact ⟨s', sg, e, hsg⟩
  -- a holder that is active, waits only at lower levels and for no meeting, and spins only at
  -- lower levels, cannot be
  have hcont : ∀ u, (∃ thu, k.get u = some thu ∧ (∀ r, thu.status ≠ .done r) ∧
        ∀ u' f, thu.status = .blocked (.join u' f) → jn u u') →
      (∀ b' s'' m' π', bg.slot b' s'' = some (.wait u m') → bg.protocol b' = some π' →
        π'.level m' < L) →
      (∀ thu r' n' v' f', k.get u = some thu → k.live thu.status = false →
        thu.status = .blocked (.bar (.rdv (.gathered r' n' v' f'))) → False) →
      (∀ b' n' π', SpinsAt bg rg k u b' n' → bg.protocol b' = some π' → π'.level n' < L) →
      False := by
    intro u ⟨thu, hthu, hd, hj⟩ hlv hmu hsp
    cases hl : k.live thu.status with
    | true =>
      -- it can move, so it spins, at a lower level
      obtain ⟨b', n', hs⟩ := hspin u thu hthu hl
      obtain ⟨π', -, hb', -⟩ := hs.isOpen
      exact hslow u b' n' π' hs hb' (hsp b' n' π' hs hb')
    | false =>
    cases hstu : thu.status with
    | run c' => rw [hstu] at hl; simp [Cfg.live] at hl
    | done r => exact hd r hstu
    | blocked w =>
      cases w with
      | join u' f =>
        -- a join `jn` admits cannot move, so the thread it waits for can, and spins: no such
        have hw : k.joinWakes u' = false := by rw [hstu] at hl; simpa [Cfg.live] using hl
        obtain ⟨thv, hthv, hlv'⟩ := hjn u u' (hj u' f hstu) hw
        obtain ⟨b', n', hs⟩ := hspin u' thv hthv hlv'
        exact hq u u' (hj u' f hstu) b' n' hs
      | cond q c' => rw [hstu] at hl; simp [Cfg.live] at hl
      | detach u' c' => rw [hstu] at hl; simp [Cfg.live] at hl
      | bar r =>
        cases r with
        | phase b' m' c' =>
          obtain ⟨s'', hs''⟩ := h.waits u b' m' (by rw [Cfg.barWait_of_get hthu, hstu]; rfl)
          obtain ⟨π', hb'⟩ := Option.isSome_iff_exists.1 (h.slot_protocol b' s'' _ hs'')
          obtain ⟨o', ho', -⟩ := h.object b' π' hb'
          have hm'' : ¬ m' < o'.phase := by rw [hstu] at hl; simpa [Cfg.live, ho'] using hl
          exact hlow b' π' o' u m' c' thu hb' (hlv b' s'' m' π' hs'' hb') ho' hthu hstu hm''
        | new => rw [hstu] at hl; simp [Cfg.live] at hl
        | arrive => rw [hstu] at hl; simp [Cfg.live] at hl
        | drop => rw [hstu] at hl; simp [Cfg.live] at hl
        | test => rw [hstu] at hl; simp [Cfg.live] at hl
        | free => rw [hstu] at hl; simp [Cfg.live] at hl
        | rdv q =>
          cases q with
          | gathered r' n' v' f' =>
            exact hmu thu r' n' v' f' hthu (by rw [hstu] at hl ⊢; exact hl) hstu
          | _ => rw [hstu] at hl; simp [Cfg.live] at hl
  rcases hsg with ⟨u, m, rfl, hm'⟩ | ⟨u, rfl, hlt⟩ | ⟨u, m, rfl, hm'⟩
  · -- it waits at a completed phase: it can move, so it spins, and a spinner waits for no phase
    have hwu := h.slot_waits b s' u m e
    have hwu' := hwu
    unfold Cfg.barWait at hwu
    cases hu : k.get u with
    | none => rw [hu] at hwu; cases hwu
    | some thu =>
      rw [hu] at hwu
      simp only [Option.bind_some] at hwu
      unfold Status.barWait at hwu
      split at hwu
      · rename_i b'' n'' c'' hstu
        cases hwu
        have hl : k.live thu.status = true := by rw [hstu]; simp [Cfg.live, ho, hm']
        obtain ⟨b', n', hs⟩ := hspin u thu hu hl
        rw [hs.noPhase] at hwu'; cases hwu'
      · cases hwu
  · -- idle at the phase (a member's slot or a completion right): its holder is active
    exact hcont u (h.active b s' u o.phase π hb e hnp)
      (fun b' s'' m' π' hs'' hb' => by
        have := h.level b' s'' u m' π' b s' o.phase π hs'' hb' e hb hnp; omega)
      (fun thu r' n' v' f' hthu hl hstu =>
        hmeet u thu r' n' v' f' b s' o.phase π hthu hl hstu (.inl e) hb hnp hL)
      (fun b' n' π' hs hb' => by
        -- a member's slot or a completion right, below the observer rights
        have hne : ¬ (b = b' ∧ o.phase = n' ∧ ∃ c, s' = π'.oIdx c) := fun ⟨hbb, _, c, hc⟩ => by
          subst hbb; rw [hb] at hb'; cases hb'
          unfold BarProtocol.oIdx at hc; omega
        have := hs.level π' b s' o.phase π hb' e hne hb hnp; omega)
  · -- pending at the phase before, so at this phase next: its holder is active
    exact hcont u (h.active_pend b s' u m π hb e (by omega))
      (fun b' s'' m' π' hs'' hb' => by
        have := h.level_pend b' s'' u m' π' b s' m π hs'' hb' e hb (by omega)
        rw [hm'] at this; omega)
      (fun thu r' n' v' f' hthu hl hstu =>
        hmeet u thu r' n' v' f' b s' o.phase π hthu hl hstu (.inr ⟨m, e, hm'⟩) hb hnp hL)
      (fun b' n' π' hs hb' => by
        obtain ⟨π'', o'', hb'', ho'', hph, -⟩ := hs.isOpen
        have hne : ¬ (b = b' ∧ m = n') := fun ⟨hbb, hmn⟩ => by
          subst hbb
          rw [ho] at ho''; cases ho''
          omega
        have := hs.level_pend π' b s' m π hb' e hne hb (by omega)
        rw [hm'] at this; omega)

/-! ## One level of the meetings' chain -/

/-- A status waiting for meeting `n` of rendezvous `r` with payload `v` is a wait for it. -/
private theorem rdvWait_status' {st : Status μ C R} {r : Tid} {n : Nat} {v : List Nat}
    (h : st.rdvWait = some (r, n, v)) : ∃ f, st = .blocked (.bar (.rdv (.gathered r n v f))) := by
  unfold Status.rdvWait at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- A thread waiting for meeting `n` of rendezvous `r` exists and waits for it. -/
private theorem cfg_rdvWait_some' {k : Cfg σ μ E C R} {t r : Tid} {n : Nat} {v : List Nat}
    (h : k.rdvWait t = some (r, n, v)) :
    ∃ th f, k.get t = some th ∧ th.status = .blocked (.bar (.rdv (.gathered r n v f))) := by
  unfold Cfg.rdvWait at h
  cases hg : k.get t with
  | none => rw [hg] at h; cases h
  | some th =>
    rw [hg] at h
    obtain ⟨f, hf⟩ := rdvWait_status' (show th.status.rdvWait = some (r, n, v) from h)
    exact ⟨th, f, rfl, hf⟩

/-- **One level of the meetings' chain, with spinners**: no slot waits at a meeting of level `L`
that has not completed, in a pool where every thread that can move spins (`hspin`), none at a
thread whose join a holder may wait on (`hq`), given that none waits at, and no thread spins at a
phase of, a lower level (`hlow`, `hslow`), and that no holder of an idle slot listed at a meeting
of level `L` ahead of it waits for a phase (`hphase`). As `MeetsOk.no_stuck_level`: a holder that
can move spins, at a lower level, since its slot is above the spinner's phase (`SpinsAt.cross`); a
thread that waits at a meeting with a result can move, so it spins, and spinners wait for no
meeting. -/
theorem MeetsOk.progress_level {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info}
    {k : Cfg σ μ E C R} (h : MeetsOk rg k jn) (L : Nat)
    (hspin : ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n)
    (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n)
    (hlow : ∀ (r : Tid) (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (j : Nat) (v : List Nat),
      rg.protocol r = some π → π.level j < L → rg.slot r t = some (.wait j v) →
        rg.fin r j = false → False)
    (hslow : ∀ u b n (π : BarProtocol Blk Loc Cell Info), SpinsAt bg rg k u b n →
      bg.protocol b = some π → π.level n < L → False)
    (hphase : ∀ (u : Tid) (th : Thr σ μ E C R) (b : Tid) (m : Nat) (c : C) (r t : Tid) (p : Nat)
      (π : RdvProtocol Blk Loc Cell Info) (j : Nat), k.get u = some th →
      k.live th.status = false →
      th.status = .blocked (.bar (.phase b m c)) → rg.slot r t = some (.idle u p) →
      rg.protocol r = some π → p ≤ j → j < π.meetings → t ∈ π.mem j → π.level j = L → False)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _) :
    ∀ (r : Tid) (π : RdvProtocol Blk Loc Cell Info) (t : Tid) (j : Nat) (v : List Nat),
      rg.protocol r = some π → π.level j = L → rg.slot r t = some (.wait j v) →
        rg.fin r j = false → False := by
  intro r π t j v hr hlv hs hf
  obtain ⟨o, ho, hok⟩ := h.object r π hr
  -- a thread waiting for a meeting with a result can move, so it spins: no such
  have done : ∀ u r' n' v' o', k.rdvWait u = some (r', n', v') → k.rdv? r' = some o' →
      (o'.result n').isSome = true → False := fun u r' n' v' o' hw ho' hres => by
    obtain ⟨th, f, hth, hst⟩ := cfg_rdvWait_some' hw
    have hl : k.live th.status = true := by rw [hst]; simp [Cfg.live, ho', hres]
    obtain ⟨b, n, hsp⟩ := hspin u th hth hl
    rw [hsp.noMeet] at hw; cases hw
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
      cases hl : k.live th.status with
      | true =>
        -- it can move, so it spins, at a lower level: its slot is above the spinner's phase
        obtain ⟨b, n', hsp⟩ := hspin u th hth hl
        obtain ⟨π', -, hb, -⟩ := hsp.isOpen
        exact hslow u b n' π' hsp hb (by
          have := hsp.cross π' r t' p π hb e hr j hpj hj ht'; omega)
      | false =>
      cases hst : th.status with
      | run c => rw [hst] at hl; simp [Cfg.live] at hl
      | done v => exact hd v hst
      | blocked w =>
        cases w with
        | join u' f =>
          -- a join `jn` admits cannot move, so the thread it waits for can, and spins: no such
          have hw : k.joinWakes u' = false := by rw [hst] at hl; simpa [Cfg.live] using hl
          obtain ⟨thv, hthv, hlv'⟩ := hjn u u' (hjo u' f hst) hw
          obtain ⟨b, n', hsp⟩ := hspin u' thv hthv hlv'
          exact hq u u' (hjo u' f hst) b n' hsp
        | cond q c => rw [hst] at hl; simp [Cfg.live] at hl
        | detach u' c => rw [hst] at hl; simp [Cfg.live] at hl
        | bar q =>
          cases q with
          | phase b m c => exact hphase u th b m c r t' p π j hth hl hst e hr hpj hj ht' hlv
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

/-! ## Every level -/

variable {bg : BarGhost Blk Loc Cell Info} {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}

/-- **Progress at every level**: in a pool where every thread that can move spins, keeping its
level rule (`hspin`), and none at a thread whose join a holder may wait on (`hq`), no open phase of
a barrier before the last is not full, and no slot waits at a meeting that has not completed, at
level `L`: by strong induction on the level, each kind's one-level step
(`BarsOk.progress_level`, `MeetsOk.progress_level`), a holder waiting at the other kind being at a
lower level by the level rule across kinds (`CrossOk`), and a spinner at a lower level by its own.
As `sync_no_stuck`, with spinners in place of a stuck pool. -/
theorem sync_progress_level (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn) (hc : CrossOk bg rg)
    (hspin : ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n)
    (hjn : k.JoinsLive jn) (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n) (L : Nat) :
    (∀ b (π : BarProtocol Blk Loc Cell Info) o, bg.protocol b = some π → k.bar? b = some o →
      o.phase < π.phases → o.full = false → π.level o.phase = L → False) ∧
    (∀ r (π : RdvProtocol Blk Loc Cell Info) t j v, rg.protocol r = some π → π.level j = L →
      rg.slot r t = some (.wait j v) → rg.fin r j = false → False) := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
  -- a spinner at a lower level spins at an open phase of a lower level
  have hslow : ∀ u b n (π : BarProtocol Blk Loc Cell Info), SpinsAt bg rg k u b n →
      bg.protocol b = some π → π.level n < L → False := by
    intro u b n π hs hbp hlt
    obtain ⟨π', o, hb', ho, hph, hnp, hnf⟩ := hs.isOpen
    rw [hbp] at hb'; cases hb'
    subst hph
    exact (ih (π.level o.phase) hlt).1 b π o hbp ho hnp hnf rfl
  -- a thread waiting for a phase of a lower level that has not completed waits at its open phase
  have hlowb : ∀ (b : Tid) (π : BarProtocol Blk Loc Cell Info) (o : Bar) (t : Tid) (n : Nat)
      (c : C) (th : Thr σ μ E C R), bg.protocol b = some π → π.level n < L → k.bar? b = some o →
      k.get t = some th → th.status = .blocked (.bar (.phase b n c)) → ¬ n < o.phase → False := by
    intro b π o t n c th hbp hlt ho hth hst hn
    obtain ⟨s, hs⟩ := hb.waits t b n (by rw [Cfg.barWait_of_get hth, hst]; rfl)
    obtain ⟨hph, hnp, hnf⟩ := hb.wait_open hbp ho hs hn
    subst hph
    exact (ih (π.level o.phase) hlt).1 b π o hbp ho hnp hnf rfl
  -- the rendezvous part at level `L`: a holder waiting at a phase is at a lower barrier level
  have hrdv : ∀ r π t j v, rg.protocol r = some π → π.level j = L →
      rg.slot r t = some (.wait j v) → rg.fin r j = false → False :=
    hm.progress_level L hspin hq
      (fun r π t j v hr hlt hs hf => (ih (π.level j) hlt).2 r π t j v hr rfl hs hf) hslow
      (by
        intro u th b m c r t p π j hth hl hst e hr hpj hj ht hL
        obtain ⟨s, hs⟩ := hb.waits u b m (by rw [Cfg.barWait_of_get hth, hst]; rfl)
        obtain ⟨π', hb'⟩ := Option.isSome_iff_exists.1 (hb.slot_protocol b s _ hs)
        obtain ⟨o', ho', -⟩ := hb.object b π' hb'
        have hlv := hc.bar b s u m π' r t p π hs hb' e hr j hpj hj ht
        have hm' : ¬ m < o'.phase := by rw [hst] at hl; simpa [Cfg.live, ho'] using hl
        exact hlowb b π' o' u m c th hb' (by omega) ho' hth hst hm')
      hjn
  refine ⟨hb.progress_level L hspin hq hlowb hslow ?_ hjn, hrdv⟩
  -- a holder of a barrier slot of level `L` waiting at a meeting is at a lower rendezvous level
  intro u th r n w f b s m π hth hl hst e hbp hm' hL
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
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hok'.result_isSome hn hf)
    rw [hst] at hl; simp [Cfg.live, ho', hg] at hl

/-! ## Progress -/

/-- **A pool where every thread that can move spins has none that can**: in a pool agreeing with
the barriers' and rendezvous's ghost states, with the level rule across kinds, if every thread
that can move spins at a phase, keeping the level rule of a thread waiting there (`hspin`), and
none at a thread whose join a holder may wait on (`hq`), then no thread spins, so none can move,
no thread waits for a phase that has not completed, and none for a meeting without a result. -/
theorem sync_progress (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn) (hc : CrossOk bg rg)
    (hspin : ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _)
    (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n := by exact fun _ _ h => h.elim) :
    (∀ u b n, ¬ SpinsAt bg rg k u b n) ∧ k.stuck = true ∧
    (∀ t th b n c o, k.get t = some th → th.status = .blocked (.bar (.phase b n c)) →
      k.bar? b = some o → ¬ n < o.phase → False) ∧
    (∀ t th r n v f o, k.get t = some th →
      th.status = .blocked (.bar (.rdv (.gathered r n v f))) → k.rdv? r = some o →
      o.result n = none → False) := by
  have hall := sync_progress_level hb hm hc hspin hjn hq
  have hnone : ∀ u b n, ¬ SpinsAt bg rg k u b n := fun u b n hs => by
    obtain ⟨π, o, hbp, ho, hph, hnp, hnf⟩ := hs.isOpen
    subst hph
    exact (hall (π.level o.phase)).1 b π o hbp ho hnp hnf rfl
  refine ⟨hnone, (Cfg.stuck_iff k).2 fun t th hth => ?_, fun t th b n c o hth hst ho hn => ?_,
    fun t th r n v f o hth hst ho hres => ?_⟩
  · cases hl : k.live th.status with
    | false => rfl
    | true =>
      obtain ⟨b, n, hs⟩ := hspin t th hth hl
      exact absurd hs (hnone t b n)
  · obtain ⟨s, hs⟩ := hb.waits t b n (by rw [Cfg.barWait_of_get hth, hst]; rfl)
    obtain ⟨π, hbp⟩ := Option.isSome_iff_exists.1 (hb.slot_protocol b s _ hs)
    obtain ⟨hph, hnp, hnf⟩ := hb.wait_open hbp ho hs hn
    subst hph
    exact (hall (π.level o.phase)).1 b π o hbp ho hnp hnf rfl
  · have hw : k.rdvWait t = some (r, n, v) := by simp [Cfg.rdvWait, hth, hst, Status.rdvWait]
    obtain ⟨j, hs, hn⟩ := hm.waits t r n v hw
    obtain ⟨π, hr⟩ := Option.isSome_iff_exists.1 (hm.slot_protocol r t _ hs)
    obtain ⟨o', ho', hok⟩ := hm.object r π hr
    rw [ho] at ho'; cases ho'
    cases hf : rg.fin r j with
    | false => exact (hall (π.level j)).2 r π t j v hr rfl hs hf
    | true => have := hok.result_isSome hn hf; rw [hres] at this; cases this

/-- **A pool where every thread that can move spins has no thread ready to move**: no thread can
move by a rule other than the stuck rule (`sync_progress`), and none waits for a phase or a
meeting that has not completed, so none moves by the stuck rule either. -/
theorem sync_progress_ready (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn) (hc : CrossOk bg rg)
    (hspin : ∀ u th, k.get u = some th → k.live th.status = true → ∃ b n, SpinsAt bg rg k u b n)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _)
    (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n := by exact fun _ _ h => h.elim) :
    k.readyList = [] := by
  obtain ⟨-, hstuck, hph, hrdv⟩ := sync_progress hb hm hc hspin hjn hq
  have hlive := (Cfg.stuck_iff k).1 hstuck
  unfold Cfg.readyList
  refine List.filter_eq_nil_iff.2 fun t _ => ?_
  unfold Cfg.ready
  cases hth : k.get t with
  | none => simp
  | some th =>
    have hl := hlive t th hth
    simp only [Bool.not_eq_true]
    cases hst : th.status with
    | run c => rw [hst] at hl; cases hl
    | done r => rfl
    | blocked w =>
      rw [hst] at hl
      cases w with
      | join u f => simpa [Cfg.live, Cfg.wakes] using hl
      | cond q c => cases hl
      | detach u c => cases hl
      | bar q =>
        cases q with
        | phase b n c =>
          cases ho : k.bar? b with
          | none => simp [Cfg.wakes, ho]
          | some o =>
            have hn : ¬ n < o.phase := by simpa [Cfg.live, ho] using hl
            exact (hph t th b n c o hth hst ho hn).elim
        | rdv q =>
          cases q with
          | gathered r n v f =>
            cases ho : k.rdv? r with
            | none => simp [Cfg.wakes, ho]
            | some o =>
              have hres : o.result n = none := by
                simpa [Cfg.live, ho, Option.isSome_iff_ne_none] using hl
              exact (hrdv t th r n v f o hth hst ho hres).elim
          | _ => cases hl
        | _ => cases hl

/-- **A pool with a thread that can move has one that can move and does not spin**, under the
level rules of `sync_progress`. -/
theorem exists_live_not_spinning (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn) (hc : CrossOk bg rg)
    (hex : ∃ u th, k.get u = some th ∧ k.live th.status = true)
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _)
    (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n := by exact fun _ _ h => h.elim) :
    ∃ u th, k.get u = some th ∧ k.live th.status = true ∧ ∀ b n, ¬ SpinsAt bg rg k u b n := by
  refine Classical.byContradiction fun hno => ?_
  have hspin : ∀ u th, k.get u = some th → k.live th.status = true →
      ∃ b n, SpinsAt bg rg k u b n := fun u th hth hl =>
    Classical.byContradiction fun hns =>
      hno ⟨u, th, hth, hl, fun b n hs => hns ⟨b, n, hs⟩⟩
  obtain ⟨u, th, hth, hl⟩ := hex
  obtain ⟨b, n, hs⟩ := hspin u th hth hl
  exact (sync_progress hb hm hc hspin hjn hq).1 u b n hs

/-- A thread that can move by a rule other than the stuck rule, and does not wait on a condition,
is ready to move. -/
theorem Cfg.mem_readyList_of_live {k : Cfg σ μ E C R} {u : Tid} {th : Thr σ μ E C R}
    (hth : k.get u = some th) (hl : k.live th.status = true)
    (hcond : ∀ q c, th.status ≠ .blocked (.cond q c)) : u ∈ k.readyList := by
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨th, Cfg.get_mem hth, Cfg.get_id hth⟩, ?_⟩
  unfold Cfg.ready
  rw [hth]
  dsimp only
  cases hst : th.status with
  | run c => rfl
  | done r => rw [hst] at hl; cases hl
  | blocked w =>
    rw [hst] at hl
    cases w with
    | join t f => simpa [Cfg.live, Cfg.wakes] using hl
    | cond q c => exact absurd hst (hcond q c)
    | detach t c => rfl
    | bar q =>
      cases q with
      | phase b n c =>
        cases ho : k.bar? b with
        | none => simp [Cfg.live, ho] at hl
        | some o =>
          have hn : n < o.phase := by simpa [Cfg.live, ho] using hl
          simp [Cfg.wakes, ho, hn]
      | rdv q =>
        cases q with
        | gathered r n v f =>
          cases ho : k.rdv? r with
          | none => simp [Cfg.live, ho] at hl
          | some o =>
            have hn : (o.result n).isSome = true := by simpa [Cfg.live, ho] using hl
            simp [Cfg.wakes, ho, hn]
        | _ => rfl
      | _ => rfl

/-- **A pool with a thread ready to move has one ready to move that does not spin**, under the
level rules of `sync_progress`, when no thread waits on a condition: the existence of a helper,
which the fair measure rule asks (`hhelp` of `fairEnd_of_helper_wf`, `Pool.FairMeasure`); the
helpers themselves, defined on the configuration, and the premises on their moves stay the
termination proof's. A thread waiting on a condition that does
not hold can move by a rule other than the stuck rule without being ready, so the hypothesis: such a
thread, holding the slot a spinner waits for, would leave every ready thread spinning. -/
theorem exists_ready_not_spinning (hb : BarsOk bg k jn) (hm : MeetsOk rg k jn)
    (hc : CrossOk bg rg) (hcond : ∀ u th q c, k.get u = some th → th.status ≠ .blocked (.cond q c))
    (hr : k.readyList ≠ [])
    (hjn : k.JoinsLive jn := by exact Cfg.joinsLive_none _)
    (hq : ∀ u v, jn u v → ∀ b n, ¬ SpinsAt bg rg k v b n := by exact fun _ _ h => h.elim) :
    ∃ u, u ∈ k.readyList ∧ ∀ b n, ¬ SpinsAt bg rg k u b n := by
  refine Classical.byContradiction fun hno => hr ?_
  refine sync_progress_ready hb hm hc (fun u th hth hl => ?_) hjn hq
  refine Classical.byContradiction fun hns => hno ⟨u, ?_, fun b n hs => hns ⟨b, n, hs⟩⟩
  exact Cfg.mem_readyList_of_live hth hl (hcond u th · · hth)

/-! ## A thread that tests through its pending slot -/

/-- **A thread that tests through its pending slot spins**: a thread whose view holds member slot
`s` of barrier `b` pending at phase `n` (it arrived at `n` without waiting: the entry
`π.phases + 2 + n`), with the level rule at the level of phase `n` at that slot, spins at `n`, in a
pool agreeing with the barriers' ghost state, while phase `n` has not completed and the thread
waits for no phase and no meeting. The slot is pending at `n` in the ghost state (`BarOk.slot`),
which puts the barrier's open phase at `n`, before the last and not full (`BarsOk.pend_open`), and
the level rule at the slot gives the barrier fields (`BarGhost.levelOk_slots`). The level rule and
the rendezvous field (`SpinsAt.cross`) are hypotheses: the phase rule's test through a pending slot
asks no level rule, so the specification of the spinning thread gives them, from its view at its
test. -/
theorem SpinsAt.of_pend (hb : BarsOk bg k jn) {t b : Tid} {s n : Nat}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} (ho : k.bar? b = some o) (hn : ¬ n < o.phase)
    (hv : bg.view t b s = some (π, π.phases + 2 + n)) (hsl : s < π.slots)
    (hl : (bg.view t).LevelOk b s (π.level n))
    (hw : k.barWait t = none) (hr : k.rdvWait t = none)
    (hcross : ∀ r t' p (π' : RdvProtocol Blk Loc Cell Info), rg.slot r t' = some (.idle t p) →
      rg.protocol r = some π' → π'.above t' p (π.level n)) :
    SpinsAt bg rg k t b n := by
  obtain ⟨hbp, sg, hsg, hwho, hent⟩ := BarGhost.view_eq_some hv
  obtain ⟨o₀, ho₀, hok⟩ := hb.object b π hbp
  rw [ho] at ho₀; cases ho₀
  -- the slot is the thread's, pending at `n`
  have hs : bg.slot b s = some (.pend t n) := by
    have hsok := hok.slot s hsl
    rw [hsg] at hsok
    cases sg with
    | idle u m => simp only [BarSlot.entry] at hent; simp only [slotOk] at hsok; omega
    | wait u m => simp only [BarSlot.entry] at hent; simp only [slotOk] at hsok; omega
    | pend u m =>
      simp only [BarSlot.who, BarSlot.entry] at hwho hent
      subst hwho
      rw [hsg, show m = n by omega]
  have hls := BarGhost.levelOk_slots hl
  refine ⟨hw, hr, ⟨π, o, hbp, ho, hb.pend_open hbp ho hs hn⟩, ?_, ?_, ?_, ⟨π, hbp, .inl ⟨s, hs⟩⟩⟩
  · intro π₀ b' s' n' π' hb₀ hs' _ hb' hn'
    rw [hbp] at hb₀; cases hb₀
    refine hls.1 b' s' n' π' (fun ⟨hbb, hss⟩ => ?_) hs' hb' hn'
    subst hbb hss
    rw [hs] at hs'; cases hs'
  · intro π₀ b' s' n' π' hb₀ hs' hex hb' hn'
    rw [hbp] at hb₀; cases hb₀
    refine hls.2 b' s' n' π' (fun ⟨hbb, hss⟩ => ?_) hs' hb' hn'
    subst hbb hss
    rw [hs] at hs'; cases hs'
    exact hex ⟨rfl, rfl⟩
  · intro π₀ r t' p π' hb₀ hs' hr'
    rw [hbp] at hb₀; cases hb₀
    exact hcross r t' p π' hs' hr'

/-! ## A gated observer that tests -/

/-- **A gated observer that tests spins**: a thread whose view holds observer right `c` of barrier
`b` at phase `n`, before the last, with the level rule at the level of phase `n` at that right (the
test request's third case, `barRequestAssn`, which a false answer leaves as it is), spins at `n`,
in a pool agreeing with the barriers' ghost state, while phase `n` has not completed and the thread
waits for no phase and no meeting. The right has the barrier at `n` (`BarOk.obs_lag`), whose open
phase is not full (an observer right carries a phase only for a barrier with a member,
`BarProtocol.obsPhased`), and the level rule at the right gives the barrier fields
(`BarGhost.levelOk_slots`). The rendezvous field (`SpinsAt.cross`) is a hypothesis: the phase
rule's test asks no level rule across kinds, so the specification of the spinning thread gives it,
as it does when the thread holds no rendezvous slot. -/
theorem SpinsAt.of_obs (hb : BarsOk bg k jn) {t b : Tid} {c n : Nat}
    {π : BarProtocol Blk Loc Cell Info} {o : Bar} (ho : k.bar? b = some o) (hn : ¬ n < o.phase)
    (hv : bg.view t b (π.oIdx c) = some (π, n)) (hc : c < π.observers) (hnp : n < π.phases)
    (hl : (bg.view t).LevelOk b (π.oIdx c) (π.level n))
    (hw : k.barWait t = none) (hr : k.rdvWait t = none)
    (hcross : ∀ r t' p (π' : RdvProtocol Blk Loc Cell Info), rg.slot r t' = some (.idle t p) →
      rg.protocol r = some π' → π'.above t' p (π.level n)) :
    SpinsAt bg rg k t b n := by
  obtain ⟨hbp, sg, hsl, hwho, hent⟩ := BarGhost.view_eq_some hv
  obtain ⟨o₀, ho₀, hok⟩ := hb.object b π hbp
  rw [ho] at ho₀; cases ho₀
  -- the right is the thread's, idle at `n`
  obtain ⟨m, hsl', hm⟩ : ∃ m, bg.slot b (π.oIdx c) = some (.idle t n) ∧ π.obsAt m = n := by
    rcases hok.obs c hc with e | ⟨t', m, e⟩ <;> rw [hsl] at e <;> cases e
    simp only [BarSlot.who, BarSlot.entry] at hwho hent
    subst hwho
    exact ⟨m, by rw [hsl, hent], hent⟩
  have hph : o.phase = n := by
    obtain ⟨h1, -, -⟩ := hok.lag c t n hc hsl' hnp
    omega
  -- the barrier has a member, whose slot is there before the phases are over: not full
  have hsl0 : 0 < π.slots :=
    ((BarProtocol.obsPhased_iff π).1 (BarProtocol.obsAt_lt (π := π) (m := m) (by omega)).1).2.2
  have hnf : o.full = false := by
    cases e : o.full
    · rfl
    · have hb0 := hok.bound 0 hsl0
      rw [hok.full e 0 hsl0] at hb0
      simp only [slotIn] at hb0
      omega
  have hls := BarGhost.levelOk_slots hl
  refine ⟨hw, hr, ⟨π, o, hbp, ho, hph, hnp, hnf⟩, ?_, ?_, ?_, ⟨π, hbp, .inr ⟨c, hc, hsl'⟩⟩⟩
  · intro π₀ b' s' n' π' hb₀ hs hex hb' hn'
    rw [hbp] at hb₀; cases hb₀
    refine hls.1 b' s' n' π' (fun ⟨hbb, hss⟩ => hex ⟨hbb, ?_, c, hss⟩) hs hb' hn'
    subst hbb hss
    rw [hsl'] at hs; cases hs; rfl
  · intro π₀ b' s' n' π' hb₀ hs _ hb' hn'
    rw [hbp] at hb₀; cases hb₀
    refine hls.2 b' s' n' π' (fun ⟨hbb, hss⟩ => ?_) hs hb' hn'
    subst hbb hss
    rw [hsl'] at hs; cases hs
  · intro π₀ r t' p π' hb₀ hs hr'
    rw [hbp] at hb₀; cases hb₀
    exact hcross r t' p π' hs hr'

end FVM.Concurrency
