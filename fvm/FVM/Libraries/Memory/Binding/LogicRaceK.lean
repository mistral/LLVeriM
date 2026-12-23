import FVM.Libraries.Memory.Binding.LogicRace

/-!
# The named pool invariant at any ghost component

`PInvX` (`FVM.Libraries.Memory.Binding.LogicRace`) names the parts of the pool invariant at the
join permissions: the shared resource's part, each thread's part and the unowned remainder of the
memory's view. At another ghost component `K` (the barriers', the rendezvous's, both together) the
invariant also holds what the component holds (`K.Hold g k`: the resources handed in at a barrier's
phase and not yet taken out, say). `PInvXK` names that part too (`h`), so that a proof can follow
the held resource the way `PInvX` follows the threads' parts.
Provisional: no released language uses it yet, so a release may change or remove it without an
alias (docs: building a language on FVM, "Keeping in step with FVM").

* `PInvXK`, `PInvXK.pinv`, `PInv.namedK`: the named invariant, the invariant from it, and names for
  the parts of every invariant; `PInvXK.part`, `PInvXK.hold_part`: each named part is part of the
  memory's view.
* **The moves that are not the component's keep the held part exactly**: a running thread's step
  (`PInvXK.step_run`, the step's triple applied with the others' parts, the held part and the
  remainder as its frame), a join (`PInvXK.step_join`), a wake-up (`PInvXK.step_wake`) and a detach
  (`PInvXK.step_detach`), each with the conclusions of its `PInvX` form at the component's views.
* **A component's move exchanges between the moving thread and the held part only**
  (`PInvXK.step_bar`, from `K.bar_step`): the moving thread's part and the held part together are
  the same resource before and after; the other threads' parts, the shared part and the remainder
  stay.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}
  {K : PGhost X σ μ E C R Blk Loc Cell Info}

section NamedInvK

open Lean.Order Std.WP

/-- **The pool invariant at a component, with named parts**: `PInv`'s clauses, with the shared
resource's part `rS`, each thread's part `ρ j`, the part `h` the component holds (`K.Hold g k`)
and the unowned remainder `c` of the memory's view named: the view is `c ⊎ (rS ⊎ (ρ ⊎ h))`. -/
structure PInvXK (sp : PSpec p X K) (po : POrc) (g : K.St) (k : Cfg σ μ E C R)
    (rS c h : Res Blk Loc Cell Info) (ρ : Tid → Res Blk Loc Cell Info) : Prop where
  /-- the memory is well formed -/
  wf : Wf k.mem
  /-- only finished threads have been joined -/
  jd : JoinedDone k
  /-- the ghost state agrees with the configuration -/
  ok : K.Ok g k
  /-- the ids form a spawn tree -/
  ids : k.IdsOk
  /-- the shared resource's part -/
  sh : sp.S k.mem rS
  /-- each thread's part satisfies its assertion -/
  ta : ∀ j ∈ k.thr.map Thr.id, threadAssn sp po g k j (ρ j)
  /-- the component's part holds what it holds -/
  hold : K.Hold g k h
  /-- the remainder, the shared part, the threads' parts and the held part make the view -/
  sum : ∃ bt b w, JoinAll ρ (k.thr.map Thr.id) bt ∧ Res.Join bt h b ∧ Res.Join rS b w ∧
    Res.Join c w (view k.mem)

/-- **The named invariant is the invariant.** -/
theorem PInvXK.pinv {sp : PSpec p X K} {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) : PInv sp po g k := by
  obtain ⟨bt, b, w, hbt, hbh, hw, hc⟩ := hk.sum
  exact ⟨hk.wf, hk.jd, hk.ok, ⟨w, c, hc, rS, b, hw, hk.sh, bt, h, hbh,
    sepAll_of_joinAll hbt hk.ta, hk.hold⟩, hk.ids⟩

/-- **A thread's named part is part of the memory's view.** -/
theorem PInvXK.part {sp : PSpec p X K} {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {j : Tid} (hj : j ∈ k.thr.map Thr.id) :
    ViewPart (ρ j) k.mem := by
  obtain ⟨bt, b, w, hbt, hbh, hw, hc⟩ := hk.sum
  obtain ⟨o, ho⟩ := hbt.part hj
  exact ViewPart.of_join ho (ViewPart.of_join hbh (ViewPart.of_join hw.comm ⟨c, hc⟩))

/-- **The held part is part of the memory's view.** -/
theorem PInvXK.hold_part {sp : PSpec p X K} {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) : ViewPart h k.mem := by
  obtain ⟨bt, b, w, -, hbh, hw, hc⟩ := hk.sum
  exact ViewPart.of_join hbh.comm (ViewPart.of_join hw.comm ⟨c, hc⟩)

end NamedInvK

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}
  {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **The pool invariant at a component has named parts**, the held part among them. -/
theorem PInv.namedK {sp : PSpec p X K} {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    (hk : PInv sp po g k) : ∃ rS c h ρ, PInvXK sp po g k rS c h ρ := by
  obtain ⟨hwf, hjd, hgo, ⟨w, c, hc, rS, b, hw, hS, bt, h, hbh, hs, hH⟩, hok⟩ := hk
  obtain ⟨ρ, hbt, hρ⟩ := joinAll_of_sepAll hok.nodup hs
  exact ⟨rS, c, h, ρ, hwf, hjd, hgo, hok, hS, hρ, hH, bt, b, w, hbt, hbh, hw, hc⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}
  {K : PGhost X σ μ E C R Blk Loc Cell Info}

section StepsK

open Lean.Order Std.WP

/-- **A wake-up keeps the named invariant at a component**, every part as it was: the waiting
thread's assertion turns into its assertion at its resumption on the same part (`PSpec.wake`), and
the component holds what it held. -/
theorem PInvXK.step_wake (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i : Tid} {th : Thr σ μ E C R} {q : μ → Bool} {cc : C}
    (hth : k.get i = some th) (hst : th.status = .blocked (.cond q cc)) (hq : q k.mem = true) :
    PInvXK sp po g (k.unblock i th cc) rS c h ρ := by
  have hcase : StepCase p po k i _ (k.unblock i th cc) := StepCase.wake hth hst hq
  have hok' := hcase.idsOk hk.ids
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hu := Cfg.get_unblock k cc hth
  have hids : (k.unblock i th cc).thr.map Thr.id = k.thr.map Thr.id :=
    Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  refine ⟨hk.wf, fun j u hu' huj => ?_, K.ok_wake g k i th q cc hk.ok hk.jd hk.ids hth hst hq,
    hok', hk.sh, ?_, by rw [K.hold_bars g k (k.unblock i th cc) rfl]; exact hk.hold, bt, b, w,
    by rw [hids]; exact hbt, hbh, hw, hcw⟩
  · rw [hu] at hu'
    split at hu'
    · cases hu'; simp [hthj] at huj
    · exact hk.jd j u hu' huj
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      have := hk.ta j hj
      rw [threadAssn_of hth hthj, hst] at this
      simp only [threadAssn, hu, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf]
      exact sp.wake j (K.ix g j) (K.view g j) q cc _ _ _ _
        (by simp only [Cfg.stateOf, p.L.get_set]; exact hq) this
    · have := hk.ta j hj
      simp only [threadAssn, hu, hji, ite_false] at this ⊢
      exact this

/-- **A detach keeps the named invariant at a component**, every part as it was: the detacher's
blocked assertion carries its assertion at its resumption, at its view after the detach, on the
same part, and the component holds what it held. -/
theorem PInvXK.step_detach (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i t : Tid} {th u : Thr σ μ E C R} {cc : C}
    (hth : k.get i = some th) (hst : th.status = .blocked (.detach t cc))
    (hu : k.get t = some u) (huj : u.joined = false) (hud : u.detached = false) :
    PInvXK sp po (K.detach g i t) (k.detachT i t th u cc) rS c h ρ := by
  have hcase : StepCase p po k i _ (k.detachT i t th u cc) := StepCase.detach hth hst hu huj hud
  have hok' := hcase.idsOk hk.ids
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hWi := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hWi
  obtain ⟨⟨xt, hJ⟩, hWi'⟩ := hWi
  obtain ⟨hti, -⟩ := K.join_live g k i t xt hk.ok (Cfg.has_of_get hth) hJ
  obtain ⟨hvi, hvo⟩ := K.view_detach g k i t _ hk.ok hJ
  have hget := Cfg.get_detachT_ne k cc hth hu hti
  have hids : (k.detachT i t th u cc).thr.map Thr.id = k.thr.map Thr.id :=
    Cfg.ids_detachT _ _ hth hu
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  refine ⟨by rw [Cfg.detachT_mem]; exact hk.wf, ?_,
    K.ok_detach g k i th u t cc xt hk.ok hk.jd hk.ids hth hst hu huj hud hJ, hok',
    by rw [Cfg.detachT_mem]; exact hk.sh, ?_,
    by rw [K.hold_detach, K.hold_bars g k (k.detachT i t th u cc) (Cfg.detachT_bars _ _ _ _ _ _)];
        exact hk.hold,
    bt, b, w, by rw [hids]; exact hbt, hbh, hw, by rw [Cfg.detachT_mem]; exact hcw⟩
  · intro j w' hw' hwj
    rw [hget] at hw'
    split at hw'
    · cases hw'; simp [hthj] at hwj
    · split at hw'
      · cases hw'; exact hk.jd t u hu hwj
      · exact hk.jd j w' hw' hwj
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      simp only [threadAssn, hget, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
        Cfg.stateOf, Cfg.detachT_mem, hvi, K.ix_detach_apply]
      exact hWi'
    · have := hk.ta j hj
      by_cases hjt : j = t
      · subst hjt
        simp only [threadAssn, hget, hji, ite_true, ite_false, hu, Cfg.stateOf, Cfg.detachT_mem,
          hvo j hji, K.ix_detach_apply] at this ⊢
        exact this
      · simp only [threadAssn, hget, hji, hjt, ite_false, Cfg.stateOf, Cfg.detachT_mem,
          hvo j hji, K.ix_detach_apply] at this ⊢
        exact this

/-- **A join keeps the named invariant at a component**: the joiner's part becomes its own with the
joined thread's, the joined thread holds nothing, and the others, the shared part, the held part and
the remainder stay. -/
theorem PInvXK.step_join (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i t : Tid} {th u : Thr σ μ E C R} {f : R → C} {v : R}
    (hth : k.get i = some th) (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u)
    (hus : u.status = .done v) (huj : u.joined = false) :
    ∃ ρ' : Tid → Res Blk Loc Cell Info,
      PInvXK sp po (K.join g i t) (k.wake i t th u (f v)) rS c h ρ' ∧ Res.Join (ρ i) (ρ t) (ρ' i) ∧
      ρ' t = Res.emp ∧ ∀ j, j ≠ i → j ≠ t → ρ' j = ρ j := by
  have hcase : StepCase p po k i _ (k.wake i t th u (f v)) := StepCase.join hth hst hu hus huj
  have hok' := hcase.idsOk hk.ids
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  have hit := join_ne hth hst hu hus
  have hti : t ≠ i := Ne.symm hit
  have hi := Cfg.mem_ids_of_get hth
  have ht := Cfg.mem_ids_of_get hu
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hWi := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hWi
  have hPt := hk.ta t ht
  rw [threadAssn_of hu huj, hus] at hPt
  obtain ⟨⟨xt, hJ⟩, hWi'⟩ := hWi
  obtain rfl := K.join_ix g k i t xt hk.ok hJ
  obtain ⟨hvi, hvo⟩ := K.view_join g k i t _ u v hk.ok hu hus huj hJ
  have hw' := Cfg.get_wake k (f v) hth hu hit
  have hids : (k.wake i t th u (f v)).thr.map Thr.id = k.thr.map Thr.id := by
    unfold Cfg.wake
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
  -- the parts: `ρ i ∗ ρ t` for the joiner
  obtain ⟨O, hO, hOs⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨O₂, hO₂, hO₂s⟩ := hOs.pick ht hk.ids.nodup
  rw [setR_ne ρ _ hti] at hO₂
  obtain ⟨it, hit₁, hit₂⟩ := Res.Join.assoc' hO₂ hO
  have hρ'i : setR (setR ρ i it) t Res.emp i = it := by rw [setR_ne _ _ hit, setR_same]
  have hJA : JoinAll (setR (setR ρ i it) t Res.emp) (k.thr.map Thr.id) bt := by
    have h1 : JoinAll (setR (setR (setR ρ i it) t Res.emp) i Res.emp) (k.thr.map Thr.id) O₂ :=
      JoinAll.congr (fun j _ => by
        simp only [setR]; by_cases hji : j = i <;> by_cases hjt : j = t <;> simp_all) hO₂s
    have h2 := h1.unpick (x := it) hi hk.ids.nodup hit₂
    exact JoinAll.congr (fun j _ => by
      simp only [setR]; by_cases hji : j = i <;> by_cases hjt : j = t <;> simp_all) h2
  refine ⟨setR (setR ρ i it) t Res.emp, ⟨hk.wf, ?_,
    K.ok_join g k i th u t f v _ hk.ok hk.jd hk.ids hth hst hu hus huj hJ, hok', hk.sh, ?_,
    by rw [K.hold_join, K.hold_bars g k (k.wake i t th u (f v)) rfl]; exact hk.hold, bt, b, w,
    by rw [hids]; exact hJA, hbh, hw, hcw⟩, by rw [hρ'i]; exact hit₁, setR_same _ _ _,
    fun j hji hjt => by rw [setR_ne _ _ hjt, setR_ne _ _ hji]⟩
  · intro j w' hw'' hwj
    rw [hw'] at hw''
    split at hw''
    · cases hw''; simp [hthj] at hwj
    · split at hw''
      · cases hw''; exact ⟨v, hus⟩
      · exact hk.jd j w' hw'' hwj
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [hρ'i]
      simp only [threadAssn, hw', ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
        Cfg.stateOf, wake_mem, hvi, K.ix_join_apply]
      exact sp.join j (K.ix g j) (K.view g j) t f (K.ix g t) v _ _ _ _ _ _ it hJ
        ⟨ρ j, ρ t, hit₁, hWi', hPt⟩
    · by_cases hjt : j = t
      · subst hjt
        rw [setR_same]
        simp [threadAssn, hw', hji]
        rfl
      · rw [setR_ne _ _ hjt, setR_ne _ _ hji]
        have := hk.ta j hj
        simp only [threadAssn, hw', hji, hjt, ite_false, Cfg.stateOf, wake_mem, hvo j hji hjt,
          K.ix_join_apply] at this ⊢
        exact this

/-- **A component's move keeps the named invariant, exchanging between the moving thread and the
held part only**: the thread's part and the held part together are one resource `a` before and
after (`K.bar_step` turns the request's assertion beside the held resources into the assertion at
the new status beside the new held resources, on the same resource); the other threads' parts, the
shared part and the remainder stay. -/
theorem PInvXK.step_bar (sp : PSpec p X K) {po : POrc} {g : K.St} {k k' : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) :
    ∃ (g' : K.St) (h' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS c h' ρ' ∧ (∃ a, Res.Join (ρ i) h a ∧ Res.Join (ρ' i) h' a) ∧
      ∀ j, j ≠ i → ρ' j = ρ j := by
  have hcase : StepCase p po k i l k' := StepCase.bar hth hst hb
  have hok' := hcase.idsOk hk.ids
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  obtain ⟨hmem, hids, hoth, th', hth', hst', hhist, hj'⟩ := Cfg.barMove_keeps hth hb
  have hth'j : th'.joined = false := hj'.trans hthj
  have hWi := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hWi
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  obtain ⟨O, hO, hOs⟩ := hbt.pick hi hk.ids.nodup
  -- the thread's part and the held part: `a`
  obtain ⟨Oh, hOh, hOb⟩ := Res.Join.assoc hO hbh
  obtain ⟨a, ha, haO⟩ := Res.Join.assoc' hOh.comm hOb
  obtain ⟨g', hgo', hix, hvo, ⟨ai, h', hj', hW', hH'⟩⟩ := K.bar_step sp.Inv sp.Post sp.Wt sp.ob g
    k k' i th r l hk.ok hk.jd hk.ids hth hst hb th' hth' (po.thr i) (k.stateOf p th) th.hist a
    ⟨ρ i, h, ha, hWi, hk.hold⟩
  have hstate : k'.stateOf p th' = k.stateOf p th := by
    simp only [Cfg.stateOf, hmem, hst']
  -- the new parts: `ai` for the thread, `h'` held
  obtain ⟨bc, hbc, hab⟩ := Res.Join.assoc hj' haO
  obtain ⟨bt', hbt', hb'⟩ := Res.Join.assoc' hbc.comm hab
  refine ⟨g', h', setR ρ i ai, ⟨by rw [hmem]; exact hk.wf, fun j u hu huj => ?_, hgo', hok',
    by rw [hmem]; exact hk.sh, ?_, hH', bt', b, w, ?_, ?_, hw, by rw [hmem]; exact hcw⟩,
    ⟨a, ha, by rw [setR_same]; exact hj'⟩, fun j hji => setR_ne ρ _ hji⟩
  · by_cases hji : j = i
    · subst hji; rw [hth'] at hu; cases hu; rw [hth'j] at huj; cases huj
    · rw [hoth j hji] at hu; exact hk.jd j u hu huj
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [setR_same, threadAssn_of hth' hth'j, hstate, hhist, hix]
      exact hW'
    · rw [setR_ne ρ _ hji]
      have := hk.ta j hj
      simp only [threadAssn, hoth j hji, congrFun hix j, hvo j hji, Cfg.stateOf, hmem] at this ⊢
      exact this
  · rw [hids]
    exact hOs.unpick hi hk.ids.nodup hbt'
  · exact hb'

/-- **A running thread's step keeps the named invariant at a component**: the triple is applied with
the others' parts, the held part and the remainder, exactly, as its frame, so they are kept; the
step's post parts `rS'` (shared) and `a'` (the thread's, its child's included) come out of what the
step's thread and the shared resource held, and of cells the step creates. The child of a spawn
that orders nothing holds the empty resource (`nxK`). -/
theorem PInvXK.step_run (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i : Tid} {th : Thr σ μ E C R} {cc : C} {l₁ : List E}
    {nx : Next σ μ C R} {s' : σ} (hth : k.get i = some th) (hst : th.status = .run cc)
    (hr : (p.step i cc).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) :
    ∃ (g' : K.St) (rS' c' a' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvXK sp po g' (k.after p i th l₁ s' nx) rS' c' h ρ' ∧ sp.S (p.L.get s') rS' ∧
      nxK K p.L sp.Inv sp.Post sp.Wt i (K.ix g i) (K.view g i) nx (po.thr i) s' (th.hist ++ l₁)
        a' ∧
      (∀ j ∈ k.thr.map Thr.id, j ≠ i → ρ' j = ρ j) ∧
      (nx.child (E := E) th.next = [] → ρ' i = a') ∧
      (∀ c₀ s₀ f kd, nx = .spawn c₀ s₀ f kd → Res.Join (ρ' i) (ρ' th.next) a') ∧
      (∀ c₀ s₀ f, nx = .spawn c₀ s₀ f .unsync → ρ' th.next = Res.emp) ∧
      (∀ y, (cell? k.mem y).isSome → pm rS' y + pm a' y ≤ pm rS y + pm (ρ i) y) ∧
      (∀ y, cell? (p.L.get s') y = none → pm rS' y + pm a' y = 0) := by
  have hcase : StepCase p po k i _ (k.after p i th l₁ s' nx) := StepCase.step hth hst hr hf
  have hok' := hcase.idsOk hk.ids
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  have hid := Cfg.get_id hth
  have hi := Cfg.mem_ids_of_get hth
  have hthm := Cfg.get_mem hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  obtain ⟨O, hO, hOs⟩ := hbt.pick hi hk.ids.nodup
  -- the others with the held part: `Oh`
  obtain ⟨Oh, hOh, hOb⟩ := Res.Join.assoc hO hbh
  obtain ⟨Q0, hQ0, hQ0O⟩ := Res.Join.assoc' hOb hw
  obtain ⟨F, hF, hFv⟩ := Res.Join.assoc' hQ0O.comm hcw
  have hIi : sp.Inv i (K.ix g i) (K.view g i) cc (po.thr i) (k.stateOf p th) th.hist (ρ i) := by
    have := hk.ta i hi; rw [threadAssn_of hth hthj, hst] at this; exact this
  have hpre : Wf (p.L.get (k.stateOf p th)) ∧ own ((fun r => r = F) ∗
      withS p.L sp.S (sp.Inv i (K.ix g i) (K.view g i) cc) (po.thr i) (k.stateOf p th) th.hist)
      (p.L.get (k.stateOf p th)) := by
    rw [hget]
    exact ⟨hk.wf, view k.mem, Res.emp, Res.Join.emp_left_iff.mpr rfl, F, Q0, hFv, rfl, rS, ρ i,
      hQ0, by rw [hget]; exact hk.sh, hIi⟩
  have hpre' := own_weaken (own_congr (sep_comm _ _) hpre.2)
  have hwp := (sp.triple i (K.ix g i) (K.view g i) cc (fun r => r = F)).le_wp (po.thr i)
    (k.stateOf p th) th.hist hpre
  rw [SemM.wp_eq, hr] at hwp
  obtain ⟨hwf', hown⟩ := hwp
  dsimp only at hown
  simp only [withS] at hown
  obtain ⟨b', c'', hv', f', q, hfq, hfF, rS', a', hq, hS', hA'⟩ := hown
  subst hfF
  -- the new view: the remainder `c'' ∗ c`, the others with the held part `Oh`, the shared part
  -- and the thread's
  obtain ⟨Oq, h1, h2⟩ := Res.Join.assoc hF hfq
  obtain ⟨aO, h3, h4⟩ := Res.Join.assoc hq h1.comm
  obtain ⟨cn, h5, h6⟩ := Res.Join.assoc' h2 hv'
  -- the thread's and the others' parts apart from the held part
  obtain ⟨aOt, h3', h3h⟩ := Res.Join.assoc' hOh h3
  have hg : sp.G i k.mem (p.L.get s') := by
    have := sp.guar i (K.ix g i) (K.view g i) cc (po.thr i) (k.stateOf p th) th.hist l₁ nx s'
      hpre.1 hpre' hr
    rwa [hget] at this
  have hend : K.EndOk (K.ix g i) (K.view g i) nx :=
    sp.ends i (K.ix g i) (K.view g i) cc (po.thr i) (k.stateOf p th) th.hist l₁ nx s' hpre.1
      hpre' hr
  have hmem : (k.after p i th l₁ s' nx).mem = p.L.get s' := rfl
  have hbars : (k.after p i th l₁ s' nx).bars = k.bars := rfl
  have hself : (k.after p i th l₁ s' nx).get i =
      some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                     status := nx.status th.next } := by
    rw [Cfg.get_after p k hth, ite_eq_left rfl]
  have hview : (k.after p i th l₁ s' nx).stateOf p
      { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                status := nx.status th.next } = s' := by
    simp only [Cfg.stateOf, hmem, p.L.set_get]
  have hjd' := after_joinedDone p l₁ s' nx hk.jd hth hthj
  have hother : ∀ j ∈ k.thr.map Thr.id, j ≠ i → (k.after p i th l₁ s' nx).get j = k.get j := by
    intro j hj hji
    rw [Cfg.get_after p k hth, ite_eq_right hji]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨w, hw'⟩ := Cfg.has_iff.mp (Cfg.get_isSome_of_mem hv)
    rw [hw']; rfl
  have hOqV : ViewPart Oq (p.L.get s') := ⟨cn, h6⟩
  have hρV : ∀ j ∈ k.thr.map Thr.id, j ≠ i → ViewPart (ρ j) (p.L.get s') := by
    intro j hj hji
    obtain ⟨o, ho⟩ := hOs.part hj
    rw [setR_ne ρ _ hji] at ho
    exact ViewPart.of_join ho (ViewPart.of_join hOh
      (ViewPart.of_join h3.comm (ViewPart.of_join h4.comm hOqV)))
  -- the permission bounds
  have hbound : ∀ y, (cell? k.mem y).isSome → pm rS' y + pm a' y ≤ pm rS y + pm (ρ i) y := by
    intro y hy
    have e1 := pm_join hFv y; have e2 := pm_join hF y; have e3 := pm_join hQ0 y
    have e4 := pm_join h6 y; have e5 := pm_join h5 y; have e6 := pm_join h4 y
    have e7 := pm_join h3 y
    have hv1 := pm_view k.mem y; rw [hy] at hv1
    have hle := pm_le_one (view (p.L.get s') : Res Blk Loc Cell Info) y
    have := pm_nonneg c'' y
    simp only [ite_true] at hv1
    grind
  have hnone : ∀ y, cell? (p.L.get s') y = none → pm rS' y + pm a' y = 0 := by
    intro y hy
    have e4 := pm_join h6 y; have e5 := pm_join h5 y; have e6 := pm_join h4 y
    have e7 := pm_join h3 y
    have hv1 := pm_view (p.L.get s') y; rw [hy] at hv1
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hv1
    have := pm_nonneg c'' y; have := pm_nonneg c y; have := pm_nonneg Oh y
    have := pm_nonneg rS' y; have := pm_nonneg a' y
    grind
  by_cases hch : nx.child (E := E) th.next = []
  · -- no spawn: the thread's part is `a'`, the ghost state stays
    have hids : (k.after p i th l₁ s' nx).thr.map Thr.id = k.thr.map Thr.id := by
      simp only [Cfg.after, Cfg.save, hch, List.append_nil]
      exact Cfg.ids_upd _ (by simpa using hid)
    have hTi : threadAssn sp po g (k.after p i th l₁ s' nx) i =
        stK K sp.Inv sp.Post sp.Wt i (K.ix g i) (K.view g i) (nx.status th.next) (po.thr i) s'
          (th.hist ++ l₁) := by
      rw [threadAssn_of hself hthj, hview]
    refine ⟨g, rS', cn, a', setR ρ i a', ⟨hwf', hjd',
      K.ok_step p po g k i th cc l₁ nx s' hk.ok hk.jd hk.ids hth hst hr hf hch hend, hok', hS', ?_,
      by rw [K.hold_bars g k (k.after p i th l₁ s' nx) hbars]; exact hk.hold, aOt, aO, Oq, ?_,
      h3h, h4, h6⟩, hS', hA', fun j _ hji => setR_ne ρ _ hji, fun _ => setR_same ρ i a',
      fun c₀ s₀ f0 _ hnx => by subst hnx; simp [Next.child] at hch,
      fun c₀ s₀ f0 hnx => by subst hnx; simp [Next.child] at hch, hbound, hnone⟩
    · rw [hids]
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [setR_same, hTi, ← nxK_eq_stK th.next hch]
        exact hA'
      · rw [setR_ne ρ _ hji]
        exact TA_conv1 sp po hg hwf' hji (hother j hj hji) rfl rfl (hρV j hj hji) (hk.ta j hj)
    · rw [hids]; exact hOs.unpick hi hk.ids.nodup h3'
  · -- a spawn: the parent's and the child's parts
    cases nx with
    | cont _ => simp [Next.child] at hch
    | done _ => simp [Next.child] at hch
    | block _ => simp [Next.child] at hch
    | spawn c₀ s₀ f0 kd =>
      clear hch
      have hfresh : k.get th.next = none := hk.ids.fresh hthm
      have hni : th.next ≠ i := by rw [← hid]; exact Tid.child_ne_self _ _
      have hfreeP : K.Fresh i (K.view g i) th.next := K.fresh g k i th cc hk.ok hth hst hfresh
      -- the parent's and the child's parts; at a spawn that orders nothing, the child's is empty
      obtain ⟨x', q, hq, ap, ac, hpc, hIp, hIc, hac⟩ : ∃ (x' : X) (q : K.Gift),
          K.GiftOk (K.view g i) q ∧ ∃ ap ac, Res.Join ap ac a' ∧
            sp.Inv i (K.ix g i) (K.parent (K.view g i) th.next x' q) (f0 th.next) (po.thr i)
              s' (th.hist ++ l₁) ap ∧
            sp.Inv th.next x' (K.child q) c₀ (po.thr th.next) (p.L.set (p.L.get s') s₀) [] ac ∧
            (kd = .unsync → ac = Res.emp) := by
        cases kd
        · obtain ⟨x', q, hq, ap, ac, hpc, hIp, hIc⟩ := hA' th.next (po.thr th.next) hni hfreeP
          exact ⟨x', q, hq, ap, ac, hpc, hIp, hIc, fun h => by cases h⟩
        · obtain ⟨x', q, hq, hIp, hIc⟩ := hA' th.next (po.thr th.next) hni hfreeP
          exact ⟨x', q, hq, a', Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hIp, hIc,
            fun _ => rfl⟩
      obtain ⟨hvi, hvn, hvo⟩ := K.view_spawn g k i th cc x' q hk.ok hth hst hfresh hq
      have hnotin : th.next ∉ k.thr.map Thr.id := fun h => by
        obtain ⟨v, hv, hvn⟩ := List.mem_map.mp h
        have := Cfg.get_isSome_of_mem hv
        rw [hvn] at this
        simp [Cfg.has, hfresh] at this
      have hids : (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)).thr.map Thr.id =
          k.thr.map Thr.id ++ [th.next] := by
        simp only [Cfg.after, Cfg.save, Next.child, List.map_append, List.map_cons, List.map_nil]
        rw [Cfg.ids_upd _ (by simpa using hid)]
      have hixo : ∀ j, j ≠ th.next → K.ix (K.spawn g i th.next x' q) j = K.ix g j :=
        fun j hj => by rw [K.ix_spawn, ite_eq_right hj]
      have hTi : threadAssn sp po (K.spawn g i th.next x' q)
          (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)) i =
          sp.Inv i (K.ix g i) (K.parent (K.view g i) th.next x' q) (f0 th.next) (po.thr i) s'
            (th.hist ++ l₁) := by
        rw [threadAssn_of hself hthj, hview, hvi, hixo i (Ne.symm hni)]
        rfl
      have hnget : (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)).get th.next =
          some { id := th.next, st := s₀, status := .run c₀ } := by
        rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
        simp [Next.child]
      have hTn : threadAssn sp po (K.spawn g i th.next x' q)
          (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)) th.next =
            sp.Inv th.next x' (K.child q) c₀ (po.thr th.next) (p.L.set (p.L.get s') s₀) [] := by
        rw [threadAssn_of hnget rfl, hvn, K.ix_spawn, ite_eq_left rfl]
        simp [stK, stOf, Cfg.stateOf, hmem]
      obtain ⟨acO, h7, h8⟩ := Res.Join.assoc hpc h3'
      obtain ⟨apO, h9, h10⟩ := Res.Join.assoc' h7.comm h8
      have hρ'i : setR (setR ρ i ap) th.next ac i = ap := by
        rw [setR_ne _ _ (Ne.symm hni), setR_same]
      have hρ'n : setR (setR ρ i ap) th.next ac th.next = ac := setR_same _ _ _
      refine ⟨K.spawn g i th.next x' q, rS', cn, a', setR (setR ρ i ap) th.next ac,
        ⟨hwf', hjd', K.ok_spawn p po g k i th cc l₁ c₀ s₀ f0 s' x' q kd hk.ok hk.jd hk.ids hth hst
          hr hq, hok', hS', ?_, ?_, aOt, aO, Oq, ?_, h3h, h4, h6⟩, hS',
        hA', fun j hj hji => ?_,
        fun h => by simp [Next.child] at h, fun _ _ _ _ _ => by rw [hρ'i, hρ'n]; exact hpc,
        fun _ _ _ e => by rw [hρ'n]; cases e; exact hac rfl, hbound, hnone⟩
      · rw [hids]
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · by_cases hji : j = i
          · subst hji; rw [hρ'i, hTi]; exact hIp
          · have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
            rw [setR_ne _ _ hjn, setR_ne ρ _ hji]
            exact TA_conv1 sp po hg hwf' hji (hother j hj hji) (hixo j hjn) (hvo j hji hjn)
              (hρV j hj hji) (hk.ta j hj)
        · rw [List.mem_singleton] at hj; subst hj
          rw [hρ'n, hTn]; exact hIc
      · rw [K.hold_spawn, K.hold_bars g k (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)) hbars]
        exact hk.hold
      · rw [hids]
        refine JoinAll.snoc (JoinAll.congr (fun j hj => ?_) (hOs.unpick hi hk.ids.nodup h9)) ?_
        · exact (setR_ne _ _ (ne_of_mem_not_mem hnotin hj)).symm
        · rw [hρ'n]; exact h10
      · have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
        rw [setR_ne _ _ hjn, setR_ne ρ _ hji]

end StepsK

end FVM.Memory.Binding
