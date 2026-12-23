import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.NoRootKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlExitAddrs

/-!
# What a move keeps of the mark invariant (`atexit_keep`, `thrExit_noParMark`)

No move of a well-formed or exit-processing thread registers an exit handler, on the mover
(`ctl_atexit_keep`, `ctl_exit_hh`; a join's wake-up keeps the state) or on a thread it creates
(`child_atexit`; exit processing creates none, `exit_no_new`); and an exit-processing move logs no
mark (its signature is empty, `sig_exitFrame`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

section Keep
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick}

/-- **A spawned thread's set-up registers no exit handler** (`childCtl`'s `.init (pure ct)`): its
`errno` block's allocation and write (`errnoNew`, `errnoInit`), then its start call. -/
theorem ctl_atexit_initPure (hsp : m.spawns = true) (ct : CallTarget) {st₀ : StG (GMem pick)}
    (hat : st₀.atexit.handlers = []) :
    StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ => s₁.atexit.handlers = [] := by
  letI : Who := Who.ofTid i
  refine stepCtl_hh hsp ?_ hat
  unfold tstepT
  refine HT.bind HT.modify' fun _ =>
    HT.pre (P' := fun s : StG (GMem pick) => s.atexit.handlers = []) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  refine ht_of_ax (Fixes.map ?_)
  by_cases hi : ‹Who›.tid = .root
  · rw [initStep_eq _ hi]
    exact Fixes.bind (Fixes.pure' _) fun _ => Fixes.pure' _
  · rw [initStep_eq_child _ hi]
    refine Fixes.bind ?_ fun _ => Fixes.bind (Fixes.pure' _) fun _ =>
      Fixes.bind ?_ fun _ => Fixes.pure' _
    · unfold errnoNew; semwalk (disch := first | rfl | trivial)
    · unfold errnoInit; semwalk (disch := first | rfl | trivial)

/-- **A move keeps the exit handlers empty**, on the moving thread and on each thread it creates. -/
theorem atexit_keep {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (_hen : m.entryBlocks = true) (hwf : ThrWfS m th ∨ ThrExit m th)
    (hat : th.st.atexit.handlers = [])
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k')
    {t : Tid} {th' : ThrG pick} (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    th'.st.atexit.handlers = [] := by
  rcases hnew with rfl | hn
  · cases hst : th.status with
    | run c =>
      obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hmv
      rw [after_get_self hk] at ht
      cases ht
      dsimp only
      rcases hwf with h | h
      · unfold ThrWfS at h; rw [hst] at h
        obtain ⟨⟨hcw, -⟩, hini⟩ := h
        have hck := ctlKind_of_wf hfr hcw
        cases c with
        | init su =>
          rcases hini with ⟨f, args, -, rfl, -⟩ | ⟨ct, rfl, -⟩
          · exact ctl_atexit_keep (i := t) (st₀ := th.st) hsp hfr hck
              (fun _ h => by cases h; exact ⟨f, args, rfl⟩) hat (po.thr t) k.mem l₀ nx s₁ hr
          · exact ctl_atexit_initPure (i := t) hsp ct hat (po.thr t) k.mem l₀ nx s₁ hr
        | _ =>
          exact ctl_atexit_keep (i := t) (st₀ := th.st) hsp hfr hck (fun _ h => nomatch h) hat
            (po.thr t) k.mem l₀ nx s₁ hr
      · unfold ThrExit at h; rw [hst] at h
        cases c with
        | mach ms =>
          cases ms with
          | exec cf st =>
            cases cf with
            | env e =>
              obtain ⟨hx, -⟩ := h
              obtain ⟨how, hhow⟩ : ∃ how, e.exit = some how := by
                rcases hx with hx | ⟨v, hx⟩ <;> exact ⟨_, hx⟩
              exact ctl_exit_hh (i := t) (st₀ := th.st) (st := st) hsp hhow hat
                (po.thr t) k.mem l₀ nx s₁ hr
            | fn _ => exact h.elim
          | call _ _ => exact h.elim
          | ret _ _ => exact h.elim
        | _ => exact h.elim
    | blocked w =>
      cases w with
      | join u kr =>
        obtain ⟨r, th'', h1, -, h3⟩ := ctl_wake hk hst hmv
        rw [h1] at ht; cases ht
        rw [h3]; exact hat
      | _ =>
        rcases hwf with h | h
        · unfold ThrWfS at h; rw [hst] at h; exact h.elim
        · unfold ThrExit at h; rw [hst] at h; exact h.elim
    | done r =>
      unfold MoveOk move at hmv
      rw [hk] at hmv
      simp [hst] at hmv
  · rcases hwf with h | h
    · exact child_atexit hfr hsp h hat hk hmv hn ht
    · rw [exit_no_new hsp h hat hk hmv hn] at ht; cases ht

end Keep

section Marks
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)
variable {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick}

/-- **An exit-processing move logs no parameter mark and no rooted window's exit** (its signature
is empty: `sig_exitFrame`). -/
theorem thrExit_noParMark (hsp : m.spawns = true) (hwf : ThrExit m th)
    (_hat : th.st.atexit.handlers = []) (_hw : ∀ w ∈ th.st.mem.mem.wins, w = 0) :
    (∀ po k k' l, k.get i = some th → MoveOk (Pg pick m) po k i l k' →
      ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) ∧
    (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick m) po k i l f k' →
      ∀ md, (.fence md : BLab O) ∈ movLabs sm race obs l →
        parOfLoc md.md md.acc = none ∧ winExitOfLoc md.md md.acc = none) := by
  have hs : ∃ e st, th.status = .run (.mach (.exec (.env e) st)) ∧ e.exit ≠ none := by
    unfold ThrExit at hwf
    cases hst : th.status with
    | run c =>
      rw [hst] at hwf
      cases c with
      | mach ms =>
        cases ms with
        | exec cf st =>
          cases cf with
          | env e =>
            refine ⟨e, st, rfl, ?_⟩
            rcases hwf.1 with hx | ⟨v, hx⟩ <;> rw [hx] <;> simp
          | fn _ => exact hwf.elim
        | call _ _ => exact hwf.elim
        | ret _ _ => exact hwf.elim
      | _ => exact hwf.elim
    | _ => rw [hst] at hwf; exact hwf.elim
  obtain ⟨e, st, hst, hex⟩ := hs
  have h := sig_exitFrame sm race obs (i := i) hsp hst hex
  refine ⟨fun po k k' l hk hmv md hm => fence_ok_of_noXmark sm race obs ?_ hm,
    fun po k k' l f hk hmv md hm => fence_ok_of_noXmark sm race obs ?_ hm⟩
  · have h1 := h.1 po k k' l hk hmv
    simp only [List.mem_singleton] at h1
    rw [h1]; simp
  · obtain ⟨vs, hv, hp⟩ := h.2 po k k' l f hk hmv
    simp only [List.mem_singleton] at hv
    subst hv
    rw [List.prefix_nil.mp hp]; simp

end Marks

end LLVM2Lean.IR.ThreadWalk
