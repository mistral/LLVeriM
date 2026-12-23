import FVM.Libraries.Memory.Binding.LogicRaceHold
import FVM.Libraries.Memory.Binding.Sim

/-!
# Race freedom at a ghost component that holds resources

The race freedom of `FVM.Libraries.Memory.Binding.LogicRace` (`PSpec.race_free_graph_modes`), at
any ghost component `K` (`PSpec p X K`), for a component whose held resource splits into holders
(`HoldSplit`, `FVM.Libraries.Memory.Binding.LogicRaceHold`): a program proved with the guard
discipline at the component (`PSpec.GuardedK`), whose component moves are all of requests the
holders account for (`HoldSplit.Adm`), orders its conflicting accesses by the run-level
happens-before with barriers and rendezvous (`RunHBS`, `PSpec.race_orderK`), so the graphs of its
runs have no race (`PSpec.race_free_graph_modesK`, `PSpec.race_free_graph_atomK`), and its SC
executions none (`PSpec.scRaceFreeA_modesK`, the chain's `hfree`).
Provisional: no released language uses it yet, so a release may change or remove it without an
alias (docs: building a language on FVM, "Keeping in step with FVM").

**The race invariant with holders** (`RaceInvS`): for an access `a` to `y`, what the threads that
do not know `a` hold of `y` (`KnowsS`), with the shared resource's part unless `y`'s guard
publishes `a` (`PublishesS`), and with the holders whose phase does not know `a` (`PhaseKnows`), is
less than all of `y`, and nothing after a write (`NeedS`). A step that is not the component's keeps
the holders' pieces; a component move moves resources as the holders say (`Flow`): a hand-in by a
thread that knows `a` makes the phase know it, a take-out from a phase that knows `a` makes the
thread know it, and otherwise the resource moves among those that do not know `a`.

**Beside `LogicRace`.** At the join permissions, with no holder (`joinHoldSplit`), the invariant
with holders is `LogicRace`'s, and `PSpec.race_free_graph_modes_of_K` gets
`PSpec.race_free_graph_modes`'s conclusion from the generic theorem. `LogicRace` keeps its own
proof of that argument, so that its names and hypotheses, which languages use, stay as released; a
release may later derive it from this module's without changing its statement.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section StepG

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}
  {K : PGhost X σ μ E C R Blk Loc Cell Info}

open Lean.Order Std.WP

/-- **A running thread's step keeps the named invariant at a component, its ghost state the old one
or a spawn's** (`PInvXK.step_run` with the ghost state named): the triple is applied with
the others' parts, the held part and the remainder, exactly, as its frame, so they are kept; the
step's post parts `rS'` (shared) and `a'` (the thread's, its child's included) come out of what the
step's thread and the shared resource held, and of cells the step creates. The child of a spawn
that orders nothing holds the empty resource (`nxK`). -/
theorem PInvXK.step_runG (sp : PSpec p X K) {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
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
      (∀ y, cell? (p.L.get s') y = none → pm rS' y + pm a' y = 0) ∧
      (g' = g ∨ ∃ n x q, g' = K.spawn g i n x q) := by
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
      fun c₀ s₀ f0 hnx => by subst hnx; simp [Next.child] at hch, hbound, hnone, .inl rfl⟩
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
        fun _ _ _ e => by rw [hρ'n]; cases e; exact hac rfl, hbound, hnone,
          .inr ⟨th.next, x', q, rfl⟩⟩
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

end StepG

/-! ## The guard discipline at a component -/

section GuardK

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **The parts before a step at a component** (`PrePart` at `K`): at a state whose memory
satisfies `Wf`, the shared resource's part `as` and thread `i`'s part `a`, which make a part of the
memory's view together, satisfy the shared resource and the thread's assertion at its view `v`, and
some id other than `i`'s is fresh for a child the step may spawn (`K.Fresh`). -/
def PrePartK (sp : PSpec p X K) (i : Tid) (x : X) (v : K.V) (c : C) (o : Orc) (s : σ)
    (h : List E) (as a : Res Blk Loc Cell Info) : Prop :=
  Wf (p.L.get s) ∧ (∃ r, Res.Join as a r ∧ ViewPart r (p.L.get s)) ∧ sp.S (p.L.get s) as ∧
    sp.Inv i x v c o s h a ∧ ∃ n, n ≠ i ∧ K.Fresh i v n

/-- **The guard discipline at a component** (`PSpec.Guarded` at `K`, the thread's view `K.V` in
place of its permissions, `nxK` in place of `nxA`): accesses to `Sh` atomic, others allowed by the
thread's part; guards in `Sh`, written by updates; a resource taken from the shared one comes with
an acquiring update of its guard, one put in with a releasing update after the step's accesses to
it. -/
structure _root_.FVM.Concurrency.PSpec.GuardedK (sp : PSpec p X K) (Sh : Loc → Prop) (gd : Loc →
    Loc) : Prop where
  /-- a step's access to `Sh` is atomic, to another cell allowed by the thread's part -/
  acc : ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, w.cell? = some y →
        (Sh y → w.isAtomic = true) ∧ (¬ Sh y → Allows a w)
  /-- the guard of a cell outside `Sh` is in `Sh` -/
  gsh : ∀ y, ¬ Sh y → Sh (gd y)
  /-- every write to a guard is an update -/
  upd : ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, ¬ Sh y → w.cell? = some (gd y) →
        w.isWrite = true → w.isUpdate = true
  /-- a resource taken from the shared one comes with an acquiring update of its guard -/
  take : ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
    ∀ (l : List E) (nx : Next σ μ C R) (s' : σ), (p.step i c).run o s = .ret l (.ok nx, s') →
      ∀ as' a' : Res Blk Loc Cell Info, sp.S (p.L.get s') as' →
        nxK K p.L sp.Inv sp.Post sp.Wt i x v nx o s' (h ++ l) a' →
        ∀ y, ¬ Sh y → (cell? (p.L.get s) y).isSome → pm as' y + pm a' y ≤ pm as y + pm a y →
          pm a y < pm a' y → ∃ w ∈ p.ext (p.L.get s) (p.L.get s'), w.UpdAt (gd y) ModeClass.acq
  /-- a resource put into the shared one comes with a releasing update of its guard, after the
  step's accesses to it -/
  dep : ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
    ∀ (l : List E) (nx : Next σ μ C R) (s' : σ), (p.step i c).run o s = .ret l (.ok nx, s') →
      ∀ as' a' : Res Blk Loc Cell Info, sp.S (p.L.get s') as' →
        nxK K p.L sp.Inv sp.Post sp.Wt i x v nx o s' (h ++ l) a' →
        ∀ y, ¬ Sh y → (cell? (p.L.get s) y).isSome → pm as' y + pm a' y ≤ pm as y + pm a y →
          pm as y < pm as' y → ∃ A w B, p.ext (p.L.get s) (p.L.get s') = A ++ w :: B ∧
            w.UpdAt (gd y) ModeClass.rel ∧
            ∀ b ∈ B, b.cell? ≠ some y

/-- **The guards are written in modes that act together, at a component** (`PSpec.GuardModes` at
`K`). -/
structure _root_.FVM.Concurrency.PSpec.GuardModesK (sp : PSpec p X K) (Sh : Loc → Prop) (gd : Loc →
    Loc)
    (ms : Loc → Md → Prop) : Prop where
  /-- no two modes of one location's class are apart -/
  nap : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false
  /-- a step's write to a guard has a mode of the guard's class -/
  wr : ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, ¬ Sh y → w.cell? = some (gd y) →
        w.isWrite = true → ms (gd y) w.mode

/-- **With no apart modes, every specification at a component writes its guards in modes that act
together.** -/
theorem _root_.FVM.Concurrency.PSpec.GuardModesK.of_noApart (sp : PSpec p X K) {Sh : Loc → Prop} {gd
    : Loc → Loc}
    (hnap : ∀ m m' : Md, ModeClass.apart m m' = false) :
    sp.GuardModesK Sh gd fun _ _ => True :=
  ⟨fun _ _ _ _ _ => hnap _ _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- **Every atomic access a step makes to a cell has a mode of the cell's class, at a component**
(`PSpec.AtomIn` at `K`). -/
def _root_.FVM.Concurrency.PSpec.AtomInK (sp : PSpec p X K) (ms : Loc → Md → Prop) : Prop :=
  ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, w.cell? = some y → w.isAtomic = true →
        ms y w.mode

/-- **Atomic accesses of one class per cell bound the writes to the guards, at a component.** -/
theorem _root_.FVM.Concurrency.PSpec.AtomInK.guardModes {sp : PSpec p X K} {Sh : Loc → Prop} {gd :
    Loc → Loc}
    {ms : Loc → Md → Prop} (hG : sp.GuardedK Sh gd)
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (h : sp.AtomInK ms) :
    sp.GuardModesK Sh gd ms :=
  ⟨hms, fun i x v c o s hh as a hpre l res s' hrun w hw y hy hc _ =>
    h i x v c o s hh as a hpre l res s' hrun w hw (gd y) hc
      ((hG.acc i x v c o s hh as a hpre l res s' hrun w hw (gd y) hc).1 (hG.gsh y hy))⟩

omit [ModeClass Md] in
/-- **A running thread's parts before its step, at a component.** -/
theorem PInvXK.prePartK {sp : PSpec p X K} {po : POrc} {g : K.St} {k : Cfg σ μ E C R}
    {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) {i : Tid} {th : Thr σ μ E C R} {cc : C}
    (hth : k.get i = some th) (hst : th.status = .run cc) :
    PrePartK sp i (K.ix g i) (K.view g i) cc (po.thr i) (k.stateOf p th) th.hist rS (ρ i) := by
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  obtain ⟨bt, b, w, hbt, hbh, hw, hcw⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hbt.pick hi hk.ids.nodup
  obtain ⟨Oh, -, hiOh⟩ := Res.Join.assoc hO hbh
  obtain ⟨Q0, hQ0, hQ0O⟩ := Res.Join.assoc' hiOh hw
  have hI := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hI
  have hfresh : k.get th.next = none := hk.ids.fresh (Cfg.get_mem hth)
  have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
  refine ⟨by rw [hget]; exact hk.wf,
    ⟨Q0, hQ0, by rw [hget]; exact ViewPart.of_join hQ0O ⟨c, hcw⟩⟩,
    by rw [hget]; exact hk.sh, hI, th.next, hni, K.fresh g k i th cc hk.ok hth hst hfresh⟩

omit [ModeClass Md] in
/-- **Every access of a run satisfies what every step's accesses do, at a component**: a
component's move logs no access. -/
theorem Reach.mem_accessK (sp : PSpec p X K) {Φ : Access Loc V Md → Prop}
    (hΦ : ∀ i x v c o s h (as a : Res Blk Loc Cell Info), PrePartK sp i x v c o s h as a →
      ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
        (p.step i c).run o s = .ret l (res, s') → ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), Φ w)
    {po : POrc} {g₀ : K.St} {k₀ k : Cfg σ μ E C R} {L : List (Ev E (Access Loc V Md))}
    (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ L k) :
    ∀ (x : Tid) (w : Access Loc V Md), (x, PoolEv.mem w) ∈ L → Φ w := by
  induction hr with
  | refl => intro x w h; cases h
  | @tail k k' L l' i hr' hs ih =>
    intro x w hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih x w hm
    obtain ⟨g, hg, -⟩ := adequacy sp h₀ hr'
    obtain ⟨rS, c, h, ρ, hk⟩ := hg.namedK
    cases hs.cases with
    | @step th cc l₁ nx s' hth hst hr hf =>
      have hpre := hk.prePartK hth hst
      have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
      simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at hm
      rcases hm with (⟨e, -, he⟩ | ⟨a, ha, he⟩) | hm
      · cases he
      · cases he
        exact hΦ i _ _ cc _ _ _ _ _ hpre l₁ (.ok nx) s' hr w (by rw [hget]; exact ha)
      · cases nx <;> simp [Next.evs] at hm
    | join hth hst hu hus huj => simp at hm
    | wake hth hst hq => simp at hm
    | bar hth hst hb =>
      obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      simp [PoolEv.isBarOrRdv] at hpe
    | detach hth hst hu _ _ => simp at hm

end GuardK

end FVM.Memory.Binding

/-! ## Knowing with barriers and rendezvous -/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section RunS

variable {E Loc V Md : Type} [ModeClass Md]

/-- **Location `l` publishes position `a` from `n` on**, with barriers and rendezvous: `a` happens
before (`RunHBS`) every acquiring update of `l` from position `n` on. -/
def PublishesS (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (l : Loc) (a : Nat) : Prop :=
  ∀ q, n ≤ q → AcqAt Lf q l → RunHBS Lf a q

/-- Publishing only grows with the position. -/
theorem PublishesS.mono {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {l : Loc} {a : Nat}
    (h : PublishesS Lf n l a) (hn : n ≤ n') : PublishesS Lf n' l a :=
  fun q hq ha => h q (Nat.le_trans hn hq) ha

/-- **A thread knows what happens before one of its core or synchronisation events below `n`**,
with barriers and rendezvous. -/
theorem knows_of_anchorS {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {j : Tid} {a u : Nat}
    {e : PoolEv E (Access Loc V Md)} (hu : Lf[u]? = some (j, e)) (he : e.isOrd = true)
    (hun : u < n) (hau : a = u ∨ RunHBS Lf a u) : KnowsS Lf n j a := by
  intro q hq hab
  have huq : RunHBS Lf u q := by
    rcases hab with ⟨e', hq', he'⟩ | ⟨y, hq'⟩
    · exact .single (.sb (Nat.lt_of_lt_of_le hun hq) hu hq' he he')
    · exact .single (.join (Nat.lt_of_lt_of_le hun hq) hu he hq')
  rcases hau with rfl | hau
  · exact huq
  · exact .trans hau huq

/-- **A spawned thread knows what happens before its spawn**, with barriers and rendezvous. -/
theorem knows_of_spawnS {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {x t : Tid} {a s : Nat}
    (hs : Lf[s]? = some (x, .spawn t)) (hsn : s < n) (has : a = s ∨ RunHBS Lf a s) :
    KnowsS Lf n t a := by
  intro q hq hab
  have hsq : RunHBS Lf s q := by
    rcases hab with ⟨e', hq', he'⟩ | ⟨y, hq'⟩
    · exact .single (.spawn (Nat.lt_of_lt_of_le hsn hq) hs hq' he')
    · exact .single (.base (.sj (Nat.lt_of_lt_of_le hsn hq) hs hq'))
  rcases has with rfl | has
  · exact hsq
  · exact .trans has hsq

/-- **A releasing update publishes what happens before it**, with barriers and rendezvous, at a
location whose writes are all
updates, each acting together with the one before it, and whose accesses are all atomic. -/
theorem publishes_of_relS {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {l : Loc} {a w : Nat}
    {x : Tid} {vr vw : V} {m : Md} (hw : Lf[w]? = some (x, .mem (.update l vr vw m)))
    (hrel : ModeClass.rel m = true) (hwn : w < n) (hU : UpdOnly Lf l) (hA : AtomOnly Lf l)
    (hN : ∀ a b, WritesNapart Lf l a b) (haw : a = w ∨ RunHBS Lf a w) : PublishesS Lf n l a := by
  intro q hq ⟨y, vr', vw', m', hq', hacq⟩
  have hwq : RunHBS Lf w q :=
    .single (.base (.sw (Nat.lt_of_lt_of_le hwn hq) hw hrel (hA w x _ hw rfl) hq' hacq
      (hA q y _ hq' rfl) (fun r z w' _ _ hr hc hW => hU r z w' hr hc hW) (hN w q)))
  rcases haw with rfl | haw
  · exact hwq
  · exact .trans haw hwq


/-- **Holder `hx` knows position `a` from `n` on**: its phase or round knows it (`PhaseKnows`). -/
def HKnows {Hx : Type} (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (tg : Hx → Option Ph)
    (hx : Hx) (a : Nat) : Prop :=
  ∃ ph, tg hx = some ph ∧ PhaseKnows Lf n ph a

/-- A holder's knowing only grows with the position. -/
theorem HKnows.mono {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat}
    {tg : Hx → Option Ph} {hx : Hx} {a : Nat} (h : HKnows Lf n tg hx a) (hn : n ≤ n') :
    HKnows Lf n' tg hx a :=
  let ⟨ph, h1, h2⟩ := h
  ⟨ph, h1, h2.mono hn⟩

end RunS

section RaceInvS

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

open Classical in
/-- **What the threads that do not know access `a` hold of cell `y`**, from position `n` on, with
the shared resource's part when location `l` does not publish `a` (`Need` with `KnowsS`,
`PublishesS`). -/
noncomputable def NeedT (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (ids : List Tid)
    (ρ : Tid → Res Blk Loc Cell Info) (rS : Res Blk Loc Cell Info) (l : Loc) (a : Nat)
    (y : Loc) : Rat :=
  (ids.map fun j => if KnowsS Lf n j a then 0 else pm (ρ j) y).sum +
    if PublishesS Lf n l a then 0 else pm rS y

open Classical in
/-- **What the holders that do not know access `a` hold of cell `y`**, from position `n` on. -/
noncomputable def HoldNeed {Hx : Type} (Lf : List (Ev E (Access Loc V Md))) (n : Nat)
    (hids : List Hx) (tg : Hx → Option Ph) (κ : Hx → Res Blk Loc Cell Info) (a : Nat)
    (y : Loc) : Rat :=
  (hids.map fun hx => if HKnows Lf n tg hx a then 0 else pm (κ hx) y).sum

/-- **The race invariant with holders** at position `n`: for every access `a` before `n` to a
cell `y` outside `Sh`, the threads that do not know `a`, with the shared resource unless `y`'s
guard publishes `a`, and the holders that do not know `a`, hold less than all of `y`, and nothing
of it when `a` writes. -/
def RaceInvS {Hx : Type} (Sh : Loc → Prop) (gd : Loc → Loc) (Lf : List (Ev E (Access Loc V Md)))
    (n : Nat) (ids : List Tid) (ρ : Tid → Res Blk Loc Cell Info) (rS : Res Blk Loc Cell Info)
    (hids : List Hx) (tg : Hx → Option Ph) (κ : Hx → Res Blk Loc Cell Info) : Prop :=
  ∀ (a : Nat) (x : Tid) (w : Access Loc V Md) (y : Loc), a < n → Lf[a]? = some (x, PoolEv.mem w) →
    w.cell? = some y → ¬ Sh y →
      NeedT Lf n ids ρ rS (gd y) a y + HoldNeed Lf n hids tg κ a y < 1 ∧
        (w.isWrite = true → NeedT Lf n ids ρ rS (gd y) a y + HoldNeed Lf n hids tg κ a y = 0)

/-- **Conflicting accesses below `n` are ordered** by the run-level happens-before with barriers
and rendezvous. -/
def OrderedS (Lf : List (Ev E (Access Loc V Md))) (n : Nat) : Prop :=
  ∀ (a b : Nat) (x y : Tid) (w w' : Access Loc V Md), a < b → b < n →
    Lf[a]? = some (x, PoolEv.mem w) → Lf[b]? = some (y, PoolEv.mem w') → w.Conflict w' →
      RunHBS Lf a b

open Classical in
/-- A thread's term counts nothing below zero. -/
theorem needT_terms_nonneg (Lf : List (Ev E (Access Loc V Md))) (n : Nat)
    (ρ : Tid → Res Blk Loc Cell Info) (a : Nat) (y : Loc) (j : Tid) :
    0 ≤ (if KnowsS Lf n j a then 0 else pm (ρ j) y) := by
  split
  · exact Rat.le_refl
  · exact pm_nonneg _ _

open Classical in
/-- What the threads and the shared part that do not know an access hold is not negative. -/
theorem needT_nonneg {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l : Loc} {a : Nat} {y : Loc} :
    0 ≤ NeedT Lf n ids ρ rS l a y := by
  unfold NeedT
  have h1 := sum_nonneg (ids := ids) fun j _ => needT_terms_nonneg Lf n ρ a y j
  have h2 : 0 ≤ (if PublishesS Lf n l a then 0 else pm rS y) := by
    split
    · exact Rat.le_refl
    · exact pm_nonneg _ _
  grind

open Classical in
/-- What the holders that do not know an access hold is not negative. -/
theorem holdNeed_nonneg {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
    {hids : List Hx} {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info} {a : Nat} {y : Loc} :
    0 ≤ HoldNeed Lf n hids tg κ a y := by
  unfold HoldNeed
  exact sum_nonneg fun hx _ => by
    split
    · exact Rat.le_refl
    · exact pm_nonneg _ _

open Classical in
/-- **What the holders that do not know an access hold does not grow along the run.** -/
theorem holdNeed_mono {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat}
    {hids : List Hx} {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info} {a : Nat} {y : Loc}
    (hn : n ≤ n') : HoldNeed Lf n' hids tg κ a y ≤ HoldNeed Lf n hids tg κ a y := by
  unfold HoldNeed
  apply sum_mono; intro hx _
  by_cases hK : HKnows Lf n tg hx a
  · simp only [hK, hK.mono hn, ite_true]; exact Rat.le_refl
  · simp only [hK, ite_false]
    split
    · exact pm_nonneg _ _
    · exact Rat.le_refl

open Classical in
/-- **The holders hold no more than their pieces.** -/
theorem holdNeed_le {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
    {hids : List Hx} {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info} {a : Nat} {y : Loc} :
    HoldNeed Lf n hids tg κ a y ≤ (hids.map fun hx => pm (κ hx) y).sum := by
  unfold HoldNeed
  apply sum_mono; intro hx _
  split
  · exact pm_nonneg _ _
  · exact Rat.le_refl

open Classical in
/-- A thread that does not know `a` counts in full. -/
theorem needT_ge {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l : Loc} {a : Nat} {y : Loc}
    {j : Tid} (hj : j ∈ ids) (hK : ¬ KnowsS Lf n j a) : pm (ρ j) y ≤ NeedT Lf n ids ρ rS l a y := by
  unfold NeedT
  have h1 := le_sum (f := fun j => if KnowsS Lf n j a then 0 else pm (ρ j) y) hj
    fun j _ => needT_terms_nonneg Lf n ρ a y j
  simp only [hK, ite_false] at h1
  have h2 : 0 ≤ (if PublishesS Lf n l a then 0 else pm rS y) := by
    split
    · exact Rat.le_refl
    · exact pm_nonneg _ _
  grind

open Classical in
/-- **A thread whose part allows an access to `z` knows an earlier access `a` to `z` that conflicts
with it**, where the threads that do not know `a`, with the holders that do not, hold less than all
of `z`, and nothing of it when `a` writes. -/
theorem knows_of_needS {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
    {ids : List Tid} {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l z : Loc}
    {hids : List Hx} {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info} {a : Nat}
    {i : Tid} {w w' : Access Loc V Md} (hi : i ∈ ids)
    (hR : NeedT Lf n ids ρ rS l a z + HoldNeed Lf n hids tg κ a z < 1 ∧
      (w.isWrite = true → NeedT Lf n ids ρ rS l a z + HoldNeed Lf n hids tg κ a z = 0))
    (hAl : Allows (ρ i) w') (hz : w'.cell? = some z)
    (hwr : w.isWrite = true ∨ w'.isWrite = true) : KnowsS Lf n i a := by
  refine Classical.byContradiction fun hK => ?_
  have hge := needT_ge (ρ := ρ) (rS := rS) (l := l) (y := z) hi hK
  have hH := holdNeed_nonneg (Lf := Lf) (n := n) (hids := hids) (tg := tg) (κ := κ) (a := a)
    (y := z)
  have hT := needT_nonneg (Lf := Lf) (n := n) (ids := ids) (ρ := ρ) (rS := rS) (l := l) (a := a)
    (y := z)
  rcases hwr with hwW | hw'W
  · have h0 := hR.2 hwW
    have hpos := pm_pos_iff.mpr (hAl z hz).1
    grind
  · have h1 := pm_eq_one_iff.mpr ((hAl z hz).2 hw'W)
    have := hR.1
    grind

open Classical in
/-- **What the threads that do not know an access hold does not grow along the run.** -/
theorem needT_mono {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l : Loc} {a : Nat}
    {y : Loc} (hn : n ≤ n') : NeedT Lf n' ids ρ rS l a y ≤ NeedT Lf n ids ρ rS l a y := by
  unfold NeedT
  have h1 := sum_mono (ids := ids)
    (f := fun j => if KnowsS Lf n' j a then 0 else pm (ρ j) y)
    (g := fun j => if KnowsS Lf n j a then 0 else pm (ρ j) y) fun j _ => by
      by_cases hK : KnowsS Lf n j a
      · simp only [hK, hK.mono hn, ite_true]; exact Rat.le_refl
      · simp only [hK, ite_false]
        split
        · exact pm_nonneg _ _
        · exact Rat.le_refl
  have h2 : (if PublishesS Lf n' l a then 0 else pm rS y) ≤
      (if PublishesS Lf n l a then 0 else pm rS y) := by
    by_cases hP : PublishesS Lf n l a
    · simp only [hP, hP.mono hn, ite_true]; exact Rat.le_refl
    · simp only [hP, ite_false]
      split
      · exact pm_nonneg _ _
      · exact Rat.le_refl
  grind

/-- **The race invariant with holders later**, past entries that are no memory access, for the
same threads, parts and holders. -/
theorem RaceInvS.later {Hx : Type} {Sh : Loc → Prop} {gd : Loc → Loc}
    {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {hids : List Hx}
    {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info}
    (h : RaceInvS Sh gd Lf n ids ρ rS hids tg κ) (hnn : n ≤ n')
    (hn : ∀ q x w, n ≤ q → q < n' → Lf[q]? ≠ some (x, PoolEv.mem w)) :
    RaceInvS Sh gd Lf n' ids ρ rS hids tg κ := by
  intro a x w y ha hw hy hSy
  have han : a < n := by
    rcases Nat.lt_or_ge a n with h' | h'
    · exact h'
    · exact absurd hw (hn a x w h' ha)
  obtain ⟨h1, h2⟩ := h a x w y han hw hy hSy
  have hle := needT_mono (Lf := Lf) (ids := ids) (ρ := ρ) (rS := rS) (l := gd y) (a := a) (y := y)
    hnn
  have hle2 := holdNeed_mono (Lf := Lf) (hids := hids) (tg := tg) (κ := κ) (a := a) (y := y) hnn
  have h0 := needT_nonneg (Lf := Lf) (n := n') (ids := ids) (ρ := ρ) (rS := rS) (l := gd y)
    (a := a) (y := y)
  have h0' := holdNeed_nonneg (Lf := Lf) (n := n') (hids := hids) (tg := tg) (κ := κ) (a := a)
    (y := y)
  exact ⟨by grind, fun hW => by have := h2 hW; grind⟩

/-- **Conflicting accesses stay ordered** later, past entries that are no memory access. -/
theorem OrderedS.later {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} (h : OrderedS Lf n)
    (hn : ∀ q x w, n ≤ q → q < n' → Lf[q]? ≠ some (x, PoolEv.mem w)) : OrderedS Lf n' := by
  intro a b x₁ x₂ w w' hab hb ha hb' hc
  have hbn : b < n := by
    rcases Nat.lt_or_ge b n with h' | h'
    · exact h'
    · exact absurd hb' (hn b x₂ w' h' hb)
  exact h a b x₁ x₂ w w' hab hbn ha hb' hc

open Classical in
/-- **What a running thread's step leaves to the thread and its child**, among those that do not
know position `a`: at most the thread's post part `a'`, which they share at a spawn, and nothing
once the thread knows `a`, and the child too at a spawn that orders the parent's earlier events
before the child's (the child of one that does not holds nothing). -/
theorem need_step_threadS {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {i t : Tid}
    {nx : Next σ μ C R} {ρ' : Tid → Res Blk Loc Cell Info} {a' : Res Blk Loc Cell Info}
    (hρnc : nx.child (E := E) t = [] → ρ' i = a')
    (hρsp : ∀ c₀ s₀ f kd, nx = .spawn c₀ s₀ f kd → Res.Join (ρ' i) (ρ' t) a')
    (hρu : ∀ c₀ s₀ f, nx = .spawn c₀ s₀ f .unsync → ρ' t = Res.emp) (a : Nat) (y : Loc) :
    (((nx.child (E := E) t).map Thr.id).map fun j =>
          if KnowsS Lf n j a then 0 else pm (ρ' j) y).sum +
        (if KnowsS Lf n i a then 0 else pm (ρ' i) y) ≤ pm a' y ∧
      ((KnowsS Lf n i a ∧ ∀ c₀ s₀ f, nx = .spawn c₀ s₀ f → KnowsS Lf n t a) →
        (((nx.child (E := E) t).map Thr.id).map fun j =>
          if KnowsS Lf n j a then 0 else pm (ρ' j) y).sum +
        (if KnowsS Lf n i a then 0 else pm (ρ' i) y) = 0) := by
  by_cases hch : nx.child (E := E) t = []
  · rw [hch, hρnc hch]
    simp only [List.map_nil, List.sum_nil]
    refine ⟨?_, fun ⟨h1, _⟩ => by simp only [h1, ite_true]; grind⟩
    split
    · have := pm_nonneg a' y; grind
    · grind
  · cases nx with
    | cont _ => simp [Next.child] at hch
    | done _ => simp [Next.child] at hch
    | block _ => simp [Next.child] at hch
    | spawn c₀ s₀ f0 kd =>
      cases kd
      case unsync =>
        -- the child of a spawn that orders nothing knows nothing, and holds nothing
        have hJ := hρsp c₀ s₀ f0 .unsync rfl
        have hp0 : pm (ρ' t) y = 0 := by rw [hρu c₀ s₀ f0 rfl]; exact pm_emp y
        have e1 : (if KnowsS Lf n t a then 0 else pm (ρ' t) y) = 0 := by
          split <;> first | rfl | exact hp0
        have e2 : (if KnowsS Lf n i a then 0 else pm (ρ' i) y) ≤ pm (ρ' i) y := by
          split <;> first | exact pm_nonneg _ _ | exact Rat.le_refl
        simp only [Next.child, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1]
        refine ⟨?_, fun ⟨h1, _⟩ => by simp only [h1, ite_true]; grind⟩
        rw [pm_join hJ, hp0]
        grind
      have hJ := hρsp c₀ s₀ f0 .sync rfl
      simp only [Next.child, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      refine ⟨?_, fun ⟨h1, h2⟩ => by simp only [h1, h2 c₀ s₀ f0 rfl, ite_true]; grind⟩
      rw [pm_join hJ]
      have := needT_terms_nonneg Lf n ρ' a y t
      have := needT_terms_nonneg Lf n ρ' a y i
      have e1 : (if KnowsS Lf n t a then 0 else pm (ρ' t) y) ≤ pm (ρ' t) y := by
        split <;> first | exact pm_nonneg _ _ | exact Rat.le_refl
      have e2 : (if KnowsS Lf n i a then 0 else pm (ρ' i) y) ≤ pm (ρ' i) y := by
        split <;> first | exact pm_nonneg _ _ | exact Rat.le_refl
      grind

open Classical in
/-- **What a running thread's step leaves to the thread, its child and the shared resource of a
cell `y` is no more than what the thread and the shared resource held, among those that do not
know an access `a` to `y` before the step**, whose events are at the positions from `n` to `n'`.
`s` is what the thread and its child hold of `y` after the step among those that do not know `a`:
at most the thread's post part `a'`, and nothing once they know `a` (`K`). The thread gains of `y`
only by an acquiring update of `y`'s guard `l` in the step, after which it knows `a` if `l`
published `a`; the shared resource gains only by a releasing update of `l` in the step, which
publishes `a` if the thread knew it. A cell that did not exist before the step does not exist after
it, since an earlier access touched it (`NoReuse`), so no one holds it. -/
theorem need_step_run_leS {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {i : Tid} {l y : Loc}
    {a : Nat} {m m' : μ} {ρ : Tid → Res Blk Loc Cell Info} {rS rS' a' : Res Blk Loc Cell Info}
    {K : Prop} {s : Rat} (hn : n ≤ n') (hU : UpdOnly Lf l) (hA : AtomOnly Lf l)
    (hN : ∀ a b, WritesNapart Lf l a b) (hs : s ≤ pm a' y) (hs0 : K → s = 0)
    (hK : KnowsS Lf n i a → K)
    (hq : ∀ q e, n ≤ q → q < n' → Lf[q]? = some (i, e) → e.isOrd = true → RunHBS Lf a q → K)
    (hbound : (cell? m y).isSome = true → pm rS' y + pm a' y ≤ pm rS y + pm (ρ i) y)
    (hnone : cell? m' y = none → pm rS' y + pm a' y = 0)
    (hnr : cell? m y = none → (cell? m' y).isSome = true → False)
    (hdep : (cell? m y).isSome = true → pm rS y < pm rS' y → ∃ q vr vw md, n ≤ q ∧ q < n' ∧
      Lf[q]? = some (i, PoolEv.mem (.update l vr vw md)) ∧ ModeClass.rel md = true)
    (htake : (cell? m y).isSome = true → pm (ρ i) y < pm a' y → ∃ q vr vw md, n ≤ q ∧ q < n' ∧
      Lf[q]? = some (i, PoolEv.mem (.update l vr vw md)) ∧ ModeClass.acq md = true) :
    s + (if PublishesS Lf n' l a then 0 else pm rS' y) ≤
      (if KnowsS Lf n i a then 0 else pm (ρ i) y) + (if PublishesS Lf n l a then 0 else pm rS y) :=
          by
  have := pm_nonneg rS y; have := pm_nonneg rS' y; have := pm_nonneg (ρ i) y
  have := pm_nonneg a' y
  have hex : pm rS y < pm rS' y ∨ pm (ρ i) y < pm a' y → (cell? m y).isSome = true := by
    intro hlt
    cases hcy : cell? m y with
    | some _ => rfl
    | none =>
      exfalso
      cases hcy' : cell? m' y with
      | none =>
        have := hnone hcy'
        grind
      | some _ => exact hnr hcy (by rw [hcy']; rfl)
  by_cases hKn : KnowsS Lf n i a
  · -- the thread knew it: the shared part only gains what the step deposits after it
    have h0 := hs0 (hK hKn)
    by_cases hdp : pm rS y < pm rS' y
    · obtain ⟨q, vr, vw, md, hq1, hq2, hqw, hrel⟩ := hdep (hex (.inl hdp)) hdp
      have hP : PublishesS Lf n' l a :=
        publishes_of_relS hqw hrel hq2 hU hA hN (.inr (hKn q hq1 (.inl ⟨_, hqw, rfl⟩)))
      simp only [hP, ite_true]
      grind
    · have hle1 : pm rS' y ≤ pm rS y := by grind
      by_cases hP : PublishesS Lf n l a
      · simp only [hP, hP.mono hn, ite_true]
        grind
      · simp only [hP, ite_false]
        grind
  · by_cases hP : PublishesS Lf n l a
    · -- the guard published it: a take synchronises with it
      simp only [hKn, hP, hP.mono hn, ite_true, ite_false]
      by_cases htk : pm (ρ i) y < pm a' y
      · obtain ⟨q, vr, vw, md, hq1, hq2, hqw, hacq⟩ := htake (hex (.inr htk)) htk
        have hRun : RunHBS Lf a q := hP q hq1 ⟨i, vr, vw, md, hqw, hacq⟩
        have := hs0 (hq q _ hq1 hq2 hqw rfl hRun)
        grind
      · grind
    · -- neither: the step keeps or loses what the thread and the shared part held
      simp only [hKn, hP, ite_false]
      cases hcy : cell? m y with
      | some v =>
        have := hbound (by rw [hcy]; rfl)
        grind
      | none =>
        cases hcy' : cell? m' y with
        | none =>
          have := hnone hcy'
          grind
        | some v' => exact (hnr hcy (by rw [hcy']; rfl)).elim


end RaceInvS

end FVM.Memory.Binding

/-! ## The steps -/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section StepsS

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

open Classical in
/-- **A running thread's step keeps the race invariant with holders**, the holders' pieces as
they were (the step keeps the held part),, and orders its accesses after the
conflicting ones before it. -/
theorem race_step_runK {Hx : Type} (sp : PSpec p X K) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.GuardedK Sh gd) {po : POrc} {k₀ : Cfg σ μ E C R} (hNR : NoReuse p po k₀)
    {Lf : List (Ev E (Access Loc V Md))} (hU : ∀ y, ¬ Sh y → UpdOnly Lf (gd y))
    (hA : ∀ y, ¬ Sh y → AtomOnly Lf (gd y)) (hSh : ∀ y, Sh y → AtomOnly Lf y)
    (hN : ∀ y, ¬ Sh y → ∀ a b, WritesNapart Lf (gd y) a b)
    {L : List (Ev E (Access Loc V Md))} {k : Cfg σ μ E C R} (hr : Reach p po k₀ L k)
    {g : K.St} {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {hids : List Hx} {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) (hJκ : JoinAll κ hids h)
    (hinv : RaceInvS Sh gd Lf L.length (k.thr.map Thr.id) ρ rS hids tg κ)
    (hord : OrderedS Lf L.length)
    {i : Tid} {th : Thr σ μ E C R} {cc : C} {l₁ : List E} {nx : Next σ μ C R} {s' : σ}
    (hth : k.get i = some th) (hst : th.status = .run cc)
    (hr1 : (p.step i cc).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) {l' t : List (Ev E (Access Loc V Md))}
    (hl' : l' = tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next)
    (hps : MoveOk p po k i l' (k.after p i th l₁ s' nx)) (ht : L ++ l' ++ t = Lf) :
    ∃ (g' : K.St) (rS' c' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvXK sp po g' (k.after p i th l₁ s' nx) rS' c' h ρ' ∧
      (g' = g ∨ ∃ n x q, g' = K.spawn g i n x q) ∧
      RaceInvS Sh gd Lf (L ++ l').length ((k.after p i th l₁ s' nx).thr.map Thr.id) ρ' rS'
        hids tg κ ∧
      OrderedS Lf (L ++ l').length := by
  obtain ⟨g', rS', c', a', ρ', hk', hS', hA', hρo, hρnc, hρsp, hρu, hbound, hnone, hg'⟩ :=
    hk.step_runG sp hth hst hr1 hf
  have hpre := hk.prePartK hth hst
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  have hid := Cfg.get_id hth
  have hi := Cfg.mem_ids_of_get hth
  have hnd := hk.ids.nodup
  have hlen : (L ++ l').length = L.length + l'.length := List.length_append
  have hmid : ∀ q, L.length ≤ q → q < L.length + l'.length → Lf[q]? = l'[q - L.length]? :=
    fun q h1 h2 => getElem?_mid ht h1 h2
  have hall : ∀ e ∈ l', e.1 = i := by rw [hl']; intro e he; exact stepLog_tid he
  have hext : ∀ q (x : Tid) (w : Access Loc V Md), L.length ≤ q → q < L.length + l'.length →
      Lf[q]? = some (x, PoolEv.mem w) → w ∈ p.ext k.mem (p.L.get s') ∧ x = i := by
    intro q x w h1 h2 hq
    rw [hmid q h1 h2] at hq
    have hm := mem_of_getElem? hq
    refine ⟨?_, hall _ hm⟩
    rw [hl'] at hm; exact stepLog_mem hm
  have hpos : ∀ w ∈ p.ext k.mem (p.L.get s'), ∃ q, L.length ≤ q ∧ q < L.length + l'.length ∧
      Lf[q]? = some (i, PoolEv.mem w) := by
    intro w hw
    have hm : (i, PoolEv.mem w) ∈ l' := by rw [hl']; exact stepLog_acc hw
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hm
    refine ⟨L.length + j, by omega, by omega, ?_⟩
    rw [hmid _ (by omega) (by omega), show L.length + j - L.length = j by omega,
      List.getElem?_eq_getElem hj, hjw]
  have hspawn : ∀ c₀ s₀ f0, nx = .spawn c₀ s₀ f0 → 0 < l'.length ∧
      Lf[L.length + l'.length - 1]? = some (i, PoolEv.spawn th.next) := by
    intro c₀ s₀ f0 hnx
    have hl2 : l' = (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s')) ++
        [(i, PoolEv.spawn th.next)] := by rw [hl', hnx, stepLog_spawn]
    have hlen' : 0 < l'.length := by
      rw [hl2]; simp only [List.length_append, List.length_singleton]; omega
    refine ⟨hlen', ?_⟩
    rw [hmid _ (by omega) (by omega), show L.length + l'.length - 1 - L.length = l'.length - 1 by
      omega]
    rw [hl2]; simp
  have hanchor : ∀ a q, L.length ≤ q → q < L.length + l'.length →
      (∃ e, Lf[q]? = some (i, e) ∧ e.isOrd = true) → (a = q ∨ RunHBS Lf a q) →
      KnowsS Lf (L.length + l'.length) i a ∧
        ∀ c₀ s₀ f0, nx = .spawn c₀ s₀ f0 → KnowsS Lf (L.length + l'.length) th.next a := by
    intro a q h1 h2 ⟨e, hq, he⟩ haq
    refine ⟨knows_of_anchorS hq he h2 haq, fun c₀ s₀ f0 hnx => ?_⟩
    obtain ⟨-, hs⟩ := hspawn c₀ s₀ f0 hnx
    apply knows_of_spawnS hs (by omega)
    rcases Nat.lt_or_ge q (L.length + l'.length - 1) with hlt | hge
    · have hqs : RunHBS Lf q (L.length + l'.length - 1) := .single (.sb hlt hq hs he rfl)
      rcases haq with rfl | haq
      · exact .inr hqs
      · exact .inr (.trans haq hqs)
    · have : q = L.length + l'.length - 1 := by omega
      subst this; exact haq
  have hKmono : ∀ a, KnowsS Lf L.length i a → KnowsS Lf (L.length + l'.length) i a ∧
      ∀ c₀ s₀ f0, nx = .spawn c₀ s₀ f0 → KnowsS Lf (L.length + l'.length) th.next a := by
    intro a hK
    refine ⟨hK.mono (by omega), fun c₀ s₀ f0 hnx => ?_⟩
    obtain ⟨hl0, hs⟩ := hspawn c₀ s₀ f0 hnx
    exact knows_of_spawnS hs (by omega) (.inr (hK _ (by omega) (.inl ⟨_, hs, rfl⟩)))
  have hids' : (k.after p i th l₁ s' nx).thr.map Thr.id =
      k.thr.map Thr.id ++ (nx.child (E := E) th.next).map Thr.id := by
    simp only [Cfg.after, Cfg.save, List.map_append]
    rw [Cfg.ids_upd _ (by simpa using hid)]
  -- the step's thread and child, after
  have hCT := need_step_threadS (Lf := Lf) (n := L.length + l'.length) hρnc hρsp hρu
  -- the parts of a cell held before the step
  obtain ⟨b, bh, w0, hb, hbh, hw0, hcw0⟩ := hk.sum
  have htot : ∀ y, pm c y + pm rS y + (k.thr.map Thr.id |>.map fun j => pm (ρ j) y).sum +
      (hids.map fun hx => pm (κ hx) y).sum ≤ 1 := by
    intro y
    have e1 := pm_join hcw0 y; have e2 := pm_join hw0 y; have e4 := pm_join hbh y
    have e3 := hb.pm y; have e5 := hJκ.pm y
    have := pm_le_one (view k.mem : Res Blk Loc Cell Info) y
    grind
  refine ⟨g', rS', c', ρ', hk', hg', ?_, ?_⟩
  · -- the race invariant after the step
    intro a x w y ha hw hy hSy
    rw [hlen] at ha
    have hH1 := holdNeed_mono (Lf := Lf) (hids := hids) (tg := tg) (κ := κ) (a := a) (y := y)
      (show L.length ≤ (L ++ l').length by rw [hlen]; omega)
    have hH2 := holdNeed_le (Lf := Lf) (n := (L ++ l').length) (hids := hids) (tg := tg) (κ := κ)
      (a := a) (y := y)
    have hH0 := holdNeed_nonneg (Lf := Lf) (n := (L ++ l').length) (hids := hids) (tg := tg)
      (κ := κ) (a := a) (y := y)
    have hNeed : NeedT Lf (L ++ l').length ((k.after p i th l₁ s' nx).thr.map Thr.id) ρ' rS' (gd y)
        a y = ((k.thr.map Thr.id).map fun j =>
          if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum +
        (((nx.child (E := E) th.next).map Thr.id).map fun j =>
          if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum +
        (if PublishesS Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) := by
      unfold NeedT; rw [hids', sum_append', hlen]
    rw [hNeed]
    have hsplit' := sum_split hi hnd
      (fun j => if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y)
    obtain ⟨hCT1, hCT2⟩ := hCT a y
    have hTi' := needT_terms_nonneg Lf (L.length + l'.length) ρ' a y i
    have hCTn : 0 ≤ (((nx.child (E := E) th.next).map Thr.id).map fun j =>
        if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum :=
      sum_nonneg fun j _ => needT_terms_nonneg Lf _ ρ' a y j
    have hS'n : 0 ≤ (if PublishesS Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) := by
      split
      · exact Rat.le_refl
      · exact pm_nonneg _ _
    have hS'le : (if PublishesS Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) ≤
        pm rS' y := by
      split
      · exact pm_nonneg _ _
      · exact Rat.le_refl
    have hrest'n : 0 ≤ ((k.thr.map Thr.id).map fun j => if j = i then 0 else
        if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum :=
      sum_nonneg fun j _ => by
        split
        · exact Rat.le_refl
        · exact needT_terms_nonneg Lf _ ρ' a y j
    by_cases han : a < L.length
    · -- an access before the step: what does not know it holds no more than before
      have hR := hinv a x w y han hw hy hSy
      unfold NeedT at hR
      have hHL := holdNeed_nonneg (Lf := Lf) (n := L.length) (hids := hids) (tg := tg) (κ := κ)
        (a := a) (y := y)
      have hnr : cell? k.mem y = none → (cell? (p.L.get s') y).isSome = true → False := by
        intro hcy hiss
        have hwL : (x, PoolEv.mem w) ∈ L := by
          have := getElem?_pre (Lf := Lf) (t := l' ++ t) (by rw [← ht, List.append_assoc]) han
          rw [this] at hw; exact mem_of_getElem? hw
        exact hNR L k i l' _ hr hps y hcy hiss x w hwL hy
      have hsplit := sum_split hi hnd
        (fun j => if KnowsS Lf L.length j a then 0 else pm (ρ j) y)
      have hmono : ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum ≤
          ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if KnowsS Lf L.length j a then 0 else pm (ρ j) y).sum := by
        apply sum_mono; intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false, hρo j hj hji]
          by_cases hK : KnowsS Lf L.length j a
          · simp [hK, hK.mono (show L.length ≤ L.length + l'.length by omega)]
          · simp only [hK, ite_false]
            split
            · exact pm_nonneg _ _
            · exact Rat.le_refl
      have hTin := needT_terms_nonneg Lf L.length ρ a y i
      have hSn : 0 ≤ (if PublishesS Lf L.length (gd y) a then 0 else pm rS y) := by
        split
        · exact Rat.le_refl
        · exact pm_nonneg _ _
      have hdepW : (cell? k.mem y).isSome = true → pm rS y < pm rS' y → ∃ q vr vw md,
          L.length ≤ q ∧ q < L.length + l'.length ∧
          Lf[q]? = some (i, PoolEv.mem (.update (gd y) vr vw md)) ∧ ModeClass.rel md = true := by
        intro hex hdep
        obtain ⟨A, wd, B, hextd, ⟨vr, vw, md, rfl, hrel⟩, -⟩ :=
          hG.dep _ _ _ _ _ _ _ _ _ hpre l₁ nx s' hr1 rS' a' hS' hA' y hSy
            (by rw [hget]; exact hex) (hbound y hex) hdep
        rw [hget] at hextd
        obtain ⟨j, hj1, -⟩ := stepLog_after (p := p) (i := i) (l₁ := l₁) (nx := nx)
          (t := th.next) hextd
        rw [← hl'] at hj1
        have hjl : j < l'.length := by
          rcases Nat.lt_or_ge j l'.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hj1; cases hj1
        refine ⟨L.length + j, vr, vw, md, by omega, by omega, ?_, hrel⟩
        rw [hmid _ (by omega) (by omega), show L.length + j - L.length = j by omega]
        exact hj1
      have htakeW : (cell? k.mem y).isSome = true → pm (ρ i) y < pm a' y → ∃ q vr vw md,
          L.length ≤ q ∧ q < L.length + l'.length ∧
          Lf[q]? = some (i, PoolEv.mem (.update (gd y) vr vw md)) ∧ ModeClass.acq md = true := by
        intro hex htk
        obtain ⟨wu, hwu, ⟨vr, vw, md, rfl, hacq⟩⟩ :=
          hG.take _ _ _ _ _ _ _ _ _ hpre l₁ nx s' hr1 rS' a' hS' hA' y hSy
            (by rw [hget]; exact hex) (hbound y hex) htk
        rw [hget] at hwu
        obtain ⟨q, hq1, hq2, hq⟩ := hpos _ hwu
        exact ⟨q, vr, vw, md, hq1, hq2, hq, hacq⟩
      have hcore := need_step_run_leS (n := L.length) (n' := L.length + l'.length) (by omega)
        (hU y hSy) (hA y hSy) (hN y hSy) hCT1 hCT2 (hKmono a)
        (fun q _ h1 h2 hq he hRun => hanchor a q h1 h2 ⟨_, hq, he⟩ (.inr hRun)) (hbound y)
        (hnone y) hnr hdepW htakeW
      constructor
      · grind
      · intro hW
        have := hR.2 hW
        grind
    · -- an access of the step: the thread held the cell, the others hold the rest
      have han' : L.length ≤ a := by omega
      obtain ⟨hwext, hxi⟩ := hext a x w han' ha hw
      rw [hxi] at hw
      have hAl := (hG.acc _ _ _ _ _ _ _ _ _ hpre l₁ (.ok nx) s' hr1 w (by rw [hget]; exact hwext) y
        hy).2 hSy
      have hp0 := pm_pos_iff.mpr (hAl y hy).1
      obtain ⟨hKa1, hKa2⟩ := hanchor a a han' ha ⟨_, hw, rfl⟩ (.inl rfl)
      have h0 := hCT2 ⟨hKa1, hKa2⟩
      have hothers : ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if KnowsS Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum ≤
          ((k.thr.map Thr.id).map fun j => if j = i then 0 else pm (ρ j) y).sum := by
        apply sum_mono; intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false, hρo j hj hji]
          split
          · exact pm_nonneg _ _
          · exact Rat.le_refl
      have hsplitpm := sum_split hi hnd (fun j => pm (ρ j) y)
      have htoty := htot y
      have hc0 := pm_nonneg c y
      have hTi0 : (if KnowsS Lf (L.length + l'.length) i a then 0 else pm (ρ' i) y) = 0 := by
        simp [hKa1]
      have hS'b : (if PublishesS Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) ≤
          pm rS y := by
        by_cases hdep : pm rS y < pm rS' y
        · have hex : (cell? k.mem y).isSome = true := by
            have h1 := pm_le_view (hk.part hi) y
            rw [pm_view] at h1
            cases hcy : cell? k.mem y with
            | some _ => rfl
            | none => rw [hcy] at h1; simp only [Option.isSome_none, Bool.false_eq_true,
                ite_false] at h1; grind
          obtain ⟨A, wd, B, hextd, ⟨vr, vw, md, rfl, hrel⟩, hB⟩ :=
            hG.dep _ _ _ _ _ _ _ _ _ hpre l₁ nx s' hr1 rS' a' hS' hA' y hSy
              (by rw [hget]; exact hex) (hbound y hex) hdep
          rw [hget] at hextd
          obtain ⟨j, hj1, hj2⟩ := stepLog_after (p := p) (i := i) (l₁ := l₁) (nx := nx)
            (t := th.next) hextd
          rw [← hl'] at hj1 hj2
          have hjl : j < l'.length := by
            rcases Nat.lt_or_ge j l'.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hj1; cases hj1
          have hja : l'[a - L.length]? = some (i, PoolEv.mem w) := by
            rw [← hmid a han' ha]; exact hw
          have hlt : a - L.length < j := by
            rcases Nat.lt_trichotomy (a - L.length) j with h | h | h
            · exact h
            · rw [h, hj1] at hja
              simp only [Option.some.injEq, Prod.mk.injEq, PoolEv.mem.injEq, true_and] at hja
              subst hja
              simp only [Access.cell?, Option.some.injEq] at hy
              exact absurd (hy ▸ hG.gsh y hSy) hSy
            · exact absurd hy (hB w (hj2 _ _ _ h hja))
          have hq : Lf[L.length + j]? = some (i, PoolEv.mem (.update (gd y) vr vw md)) := by
            rw [hmid _ (by omega) (by omega), show L.length + j - L.length = j by omega]
            exact hj1
          have hP : PublishesS Lf (L.length + l'.length) (gd y) a :=
            publishes_of_relS hq hrel (by omega) (hU y hSy) (hA y hSy) (hN y hSy)
              (.inr (.single (.sb (by omega) hw hq rfl rfl)))
          simp only [hP, ite_true]
          exact pm_nonneg _ _
        · split
          · exact pm_nonneg _ _
          · grind
      constructor
      · grind
      · intro hW
        have h1 := pm_eq_one_iff.mpr ((hAl y hy).2 hW)
        grind
  · -- conflicting accesses with one of the step's are ordered
    intro a b x₁ x₂ w w' hab hb ha hb' hc
    rw [hlen] at hb
    by_cases hbn : b < L.length
    · exact hord a b x₁ x₂ w w' hab hbn ha hb' hc
    · have hb1 : L.length ≤ b := by omega
      obtain ⟨hw'ext, hxi⟩ := hext b x₂ w' hb1 hb hb'
      rw [hxi] at hb'
      by_cases han : L.length ≤ a
      · obtain ⟨-, hxa⟩ := hext a x₁ w han (by omega) ha
        rw [hxa] at ha
        exact .single (.sb hab ha hb' rfl rfl)
      · have han' : a < L.length := by omega
        obtain ⟨z, hwz, hw'z, hwr, hat⟩ := hc
        by_cases hSz : Sh z
        · exact absurd ⟨hSh z hSz a x₁ w ha hwz, hSh z hSz b _ w' hb' hw'z⟩ hat
        · have hR := hinv a x₁ w z han' ha hwz hSz
          have hAl := (hG.acc _ _ _ _ _ _ _ _ _ hpre l₁ (.ok nx) s' hr1 w'
            (by rw [hget]; exact hw'ext) z hw'z).2 hSz
          exact knows_of_needS hi hR hAl hw'z hwr b hb1 (.inl ⟨_, hb', rfl⟩)

open Classical in
/-- **A join keeps the race invariant with holders**: the joiner knows what the joined thread knew,
and holds
what it held. -/
theorem race_step_joinK {Hx : Type} (sp : PSpec p X K) {Sh : Loc → Prop} {gd : Loc → Loc}
    {po : POrc} {Lf : List (Ev E (Access Loc V Md))} {L : List (Ev E (Access Loc V Md))}
    {k : Cfg σ μ E C R} {g : K.St} {rS c h : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} {hids : List Hx} {tg : Hx → Option Ph}
    {κ : Hx → Res Blk Loc Cell Info} (hk : PInvXK sp po g k rS c h ρ)
    (hinv : RaceInvS Sh gd Lf L.length (k.thr.map Thr.id) ρ rS hids tg κ)
    (hord : OrderedS Lf L.length)
    {i tj : Tid} {th u : Thr σ μ E C R} {f : R → C} {v : R} (hth : k.get i = some th)
    (hst : th.status = .blocked (.join tj f)) (hu : k.get tj = some u)
    (hus : u.status = .done v) (huj : u.joined = false) {t : List (Ev E (Access Loc V Md))}
    (ht : L ++ [(i, PoolEv.join tj)] ++ t = Lf) :
    ∃ ρ' : Tid → Res Blk Loc Cell Info,
      PInvXK sp po (K.join g i tj) (k.wake i tj th u (f v)) rS c h ρ' ∧
      RaceInvS Sh gd Lf (L ++ [(i, PoolEv.join tj)]).length
        ((k.wake i tj th u (f v)).thr.map Thr.id) ρ' rS hids tg κ ∧
      OrderedS Lf (L ++ [(i, PoolEv.join tj)]).length := by
  obtain ⟨ρ', hk', hJ, hρt, hρo⟩ := hk.step_join sp hth hst hu hus huj
  have hit := join_ne hth hst hu hus
  have hi := Cfg.mem_ids_of_get hth
  have htj := Cfg.mem_ids_of_get hu
  have hnd := hk.ids.nodup
  have hids0 : (k.wake i tj th u (f v)).thr.map Thr.id = k.thr.map Thr.id := by
    unfold Cfg.wake
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
  have hlen : (L ++ [(i, PoolEv.join tj)]).length = L.length + 1 := by simp
  have hjn : Lf[L.length]? = some (i, PoolEv.join tj) := by
    rw [getElem?_mid ht (Nat.le_refl _) (by simp)]; simp
  have hnotmem : ∀ (x : Tid) (w : Access Loc V Md), Lf[L.length]? ≠ some (x, PoolEv.mem w) := by
    intro x w h; rw [hjn] at h; cases h
  refine ⟨ρ', hk', ?_, ?_⟩
  · intro a x w y ha hw hy hSy
    rw [hlen] at ha
    have han : a < L.length := by
      rcases Nat.lt_or_ge a L.length with h | h
      · exact h
      · have : a = L.length := by omega
        subst this; exact absurd hw (hnotmem x w)
    have hR := hinv a x w y han hw hy hSy
    unfold NeedT at hR ⊢
    rw [hids0, hlen]
    have hH1 := holdNeed_mono (Lf := Lf) (hids := hids) (tg := tg) (κ := κ) (a := a) (y := y)
      (Nat.le_succ L.length)
    have hH0 := holdNeed_nonneg (Lf := Lf) (n := L.length + 1) (hids := hids) (tg := tg)
      (κ := κ) (a := a) (y := y)
    have hK1 : KnowsS Lf L.length i a ∨ KnowsS Lf L.length tj a → KnowsS Lf (L.length + 1) i a := by
      rintro (h | h)
      · exact knows_of_anchorS hjn rfl (by omega) (.inr (h _ (Nat.le_refl _) (.inl ⟨_, hjn, rfl⟩)))
      · exact knows_of_anchorS hjn rfl (by omega) (.inr (h _ (Nat.le_refl _) (.inr ⟨i, hjn⟩)))
    have hsum : ((k.thr.map Thr.id).map fun j =>
          if KnowsS Lf (L.length + 1) j a then 0 else pm (ρ' j) y).sum ≤
        ((k.thr.map Thr.id).map fun j => if KnowsS Lf L.length j a then 0 else pm (ρ j) y).sum := by
      refine sum_le_pair hi htj hit hnd (fun j hj hji hjt => ?_) ?_
      · rw [hρo j hji hjt]
        by_cases hK : KnowsS Lf L.length j a
        · simp [hK, hK.mono (Nat.le_succ _)]
        · simp only [hK, ite_false]
          split
          · exact pm_nonneg _ _
          · exact Rat.le_refl
      · have ht0 : (if KnowsS Lf (L.length + 1) tj a then 0 else pm (ρ' tj) y) = 0 := by
          rw [hρt]; split <;> rfl
        rw [ht0]
        have := needT_terms_nonneg Lf L.length ρ a y i
        have := needT_terms_nonneg Lf L.length ρ a y tj
        by_cases hK : KnowsS Lf L.length i a ∨ KnowsS Lf L.length tj a
        · simp only [hK1 hK, ite_true]; grind
        · rw [not_or] at hK
          simp only [hK.1, hK.2, ite_false]
          have e := pm_join hJ y
          have : (if KnowsS Lf (L.length + 1) i a then 0 else pm (ρ' i) y) ≤ pm (ρ' i) y := by
            split
            · exact pm_nonneg _ _
            · exact Rat.le_refl
          grind
    have hS : (if PublishesS Lf (L.length + 1) (gd y) a then 0 else pm rS y) ≤
        (if PublishesS Lf L.length (gd y) a then 0 else pm rS y) := by
      by_cases hP : PublishesS Lf L.length (gd y) a
      · simp [hP, hP.mono (Nat.le_succ _)]
      · simp only [hP, ite_false]
        split
        · exact pm_nonneg _ _
        · exact Rat.le_refl
    have hn := needT_nonneg (Lf := Lf) (n := L.length + 1) (ids := k.thr.map Thr.id) (ρ := ρ')
      (rS := rS) (l := gd y) (a := a) (y := y)
    unfold NeedT at hn
    constructor
    · grind
    · intro hW; have := hR.2 hW; grind
  · intro a b x₁ x₂ w w' hab hb ha hb' hc
    rw [hlen] at hb
    have hbn : b < L.length := by
      rcases Nat.lt_or_ge b L.length with h | h
      · exact h
      · have : b = L.length := by omega
        subst this; exact absurd hb' (hnotmem x₂ w')
    exact hord a b x₁ x₂ w w' hab hbn ha hb' hc


end StepsS

end FVM.Memory.Binding

/-! ## The component's moves -/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section Sums

variable {α : Type}

/-- **A sum splits along a predicate.** -/
theorem sum_filter_split (A : List α) (P : α → Bool) (f : α → Rat) :
    (A.map f).sum = ((A.filter P).map f).sum + ((A.filter fun x => !P x).map f).sum := by
  induction A with
  | nil => simp only [List.map_nil, List.filter_nil, List.sum_nil]; exact (Rat.add_zero 0).symm
  | cons x A ih =>
    cases hx : P x <;> simp [hx, ih] <;> grind

/-- **A sum over a list with an element is that element's term and the sum over the rest.** -/
theorem sum_erase [DecidableEq α] {f : α → Rat} :
    ∀ {A : List α} {x : α}, x ∈ A → (A.map f).sum = f x + ((A.erase x).map f).sum
  | y :: A, x, h => by
    by_cases hxy : y = x
    · subst hxy; simp
    · have hxA : x ∈ A := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hxy
        · exact h
      have ih := sum_erase (f := f) hxA
      simp only [List.erase_cons, beq_iff_eq, hxy, ite_false, List.map_cons, List.sum_cons, ih]
      grind

/-- **A sum over one list is at most one over another** when each term of the first is at most
the second's at a common element, and at most `0` at an element of the first only. -/
theorem sum_le_of_on [DecidableEq α] {f g : α → Rat} :
    ∀ {B A : List α}, B.Nodup → A.Nodup → (∀ x ∈ B, x ∈ A → g x ≤ f x) →
      (∀ x ∈ B, x ∉ A → g x ≤ 0) → (∀ x ∈ A, 0 ≤ f x) → (B.map g).sum ≤ (A.map f).sum
  | [], A, _, _, _, _, h0 => by simpa using sum_nonneg h0
  | x :: B, A, hB, hA, hle, hout, h0 => by
    have hxB : x ∉ B := (List.nodup_cons.mp hB).1
    have hB' : B.Nodup := (List.nodup_cons.mp hB).2
    by_cases hx : x ∈ A
    · have hperm : (A.map f).sum = f x + ((A.erase x).map f).sum := sum_erase hx
      have ih := sum_le_of_on (f := f) (g := g) hB' (hA.erase x)
        (fun z hz hzA => hle z (List.mem_cons_of_mem _ hz) (List.mem_of_mem_erase hzA))
        (fun z hz hzA => hout z (List.mem_cons_of_mem _ hz) fun hzA' => hzA
          ((List.mem_erase_of_ne (by rintro rfl; exact hxB hz)).mpr hzA'))
        (fun z hz => h0 z (List.mem_of_mem_erase hz))
      have := hle x (List.mem_cons_self ..) hx
      simp only [List.map_cons, List.sum_cons]
      grind
    · have ih := sum_le_of_on (f := f) (g := g) hB' hA
        (fun z hz hzA => hle z (List.mem_cons_of_mem _ hz) hzA)
        (fun z hz hzA => hout z (List.mem_cons_of_mem _ hz) hzA) h0
      have := hout x (List.mem_cons_self ..) hx
      simp only [List.map_cons, List.sum_cons]
      grind

/-- **A sum over the blocks' concatenation is the sum of the blocks' sums.** -/
theorem sum_flatMap {β : Type} (Bs : List (β × List α)) (f : α → Rat) :
    ((Bs.flatMap Prod.snd).map f).sum = (Bs.map fun B => (B.2.map f).sum).sum := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih =>
    rw [List.flatMap_cons, sum_append', ih]
    simp only [List.map_cons, List.sum_cons]

/-- **A sum over a list's elements in `U` is the sum over `U`** when the terms vanish outside the
list and are not negative. -/
theorem sum_restrict [DecidableEq α] {A U : List α} {f : α → Rat} (hA : A.Nodup) (hU : U.Nodup)
    (h0 : ∀ x, 0 ≤ f x) (hout : ∀ x, x ∉ A → f x = 0) :
    ((A.filter fun x => decide (x ∈ U)).map f).sum = (U.map f).sum := by
  have h1 := sum_le_of_on (f := f) (g := f) (hA.filter fun x => decide (x ∈ U)) hU
    (fun x _ _ => Rat.le_refl)
    (fun x hx hxU => absurd (by simpa using (List.mem_filter.mp hx).2) hxU) (fun x _ => h0 x)
  have h2 := sum_le_of_on (f := f) (g := f) hU (hA.filter fun x => decide (x ∈ U))
    (fun x _ _ => Rat.le_refl)
    (fun x hx hxA => by
      have : x ∉ A := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hx⟩)
      rw [hout x this]; exact Rat.le_refl)
    (fun x _ => h0 x)
  exact Rat.le_antisymm h1 h2

/-- **A sum of `if q then 0 else f x` is `if q then 0 else` the sum.** -/
theorem sum_ite_const (A : List α) (q : Prop) [Decidable q] (f : α → Rat) :
    (A.map fun x => if q then 0 else f x).sum = if q then 0 else (A.map f).sum := by
  by_cases hq : q
  · simp only [hq, ite_true]
    induction A with
    | nil => rfl
    | cons x A ih => simp only [List.map_cons, List.sum_cons, ih]; exact Rat.add_zero 0
  · simp [hq]

end Sums

section Core

/-- **A hand-in keeps what does not know an access from growing**: the mover's part `r` becomes
`r'` and the phase's pieces `X` become `X'`, with `r = r' + d` and `r + X = r' + X'`; when `d` is
not empty, a mover that knew the access made the phase know it. -/
theorem core_give (Ki Ki' PK PK' : Prop) [Decidable Ki] [Decidable Ki'] [Decidable PK]
    [Decidable PK'] (hKK : Ki → Ki') (hPP : PK → PK') {r r' X X' d : Rat} (hr' : 0 ≤ r')
    (hX : 0 ≤ X) (hd : 0 ≤ d) (hr : r = r' + d) (hcons : r + X = r' + X')
    (hev : d = 0 ∨ (Ki → PK')) :
    (if Ki' then 0 else r') + (if PK' then 0 else X') ≤
      (if Ki then 0 else r) + (if PK then 0 else X) := by
  by_cases h1 : Ki <;> by_cases h2 : Ki' <;> by_cases h3 : PK <;> by_cases h4 : PK' <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false] <;>
    first | grind | (exfalso; grind) | (rcases hev with hev | hev <;> grind)

/-- **A take-out keeps what does not know an access from growing**: `r' = r + d`,
`r + X = r' + X'`; when `d` is not empty, a phase that knew the access made the mover know it. -/
theorem core_take (Ki Ki' PK PK' : Prop) [Decidable Ki] [Decidable Ki'] [Decidable PK]
    [Decidable PK'] (hKK : Ki → Ki') (hPP : PK → PK') {r r' X X' d : Rat} (hr : 0 ≤ r)
    (hX : 0 ≤ X) (hX' : 0 ≤ X') (hd : 0 ≤ d) (hr' : r' = r + d) (hcons : r + X = r' + X')
    (hev : d = 0 ∨ (PK → Ki')) :
    (if Ki' then 0 else r') + (if PK' then 0 else X') ≤
      (if Ki then 0 else r) + (if PK then 0 else X) := by
  by_cases h1 : Ki <;> by_cases h2 : Ki' <;> by_cases h3 : PK <;> by_cases h4 : PK' <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false] <;>
    first | grind | (exfalso; grind) | (rcases hev with hev | hev <;> grind)

end Core

end FVM.Memory.Binding

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section FlowBound

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {E V Md : Type} [ModeClass Md]

open Classical in
/-- A holder that keeps its piece and tag, or holds nothing before and after, counts no more
later. -/
theorem hold_term_le {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} (hn : n ≤ n')
    {a : Nat} {y : Loc} {tg tg' : Hx → Option Ph} {κ κ' : Hx → Res Blk Loc Cell Info} {hx : Hx}
    (h : (κ' hx = κ hx ∧ tg' hx = tg hx) ∨ (κ hx = Res.emp ∧ κ' hx = Res.emp)) :
    (if HKnows Lf n' tg' hx a then 0 else pm (κ' hx) y) ≤
        (if HKnows Lf n tg hx a then 0 else pm (κ hx) y) ∧
      pm (κ' hx) y = pm (κ hx) y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    refine ⟨?_, rfl⟩
    by_cases hK : HKnows Lf n tg hx a
    · have : HKnows Lf n' tg' hx a := by
        obtain ⟨ph, hp, hk⟩ := hK; exact ⟨ph, h2.trans hp, hk.mono hn⟩
      simp only [hK, this, ite_true]; exact Rat.le_refl
    · simp only [hK, ite_false]
      split
      · exact pm_nonneg _ _
      · exact Rat.le_refl
  · rw [h1, h2]
    refine ⟨?_, rfl⟩
    have := pm_emp (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) y
    split <;> split <;> grind

open Classical in
/-- A holder of phase `ph` (or holding nothing) counts as the phase does. -/
theorem hold_term_ph {Hx : Type} {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {a : Nat}
    {y : Loc} {tg : Hx → Option Ph} {κ : Hx → Res Blk Loc Cell Info} {hx : Hx} {ph : Ph}
    (h : κ hx = Res.emp ∨ tg hx = some ph) :
    (if HKnows Lf n tg hx a then 0 else pm (κ hx) y) =
      if PhaseKnows Lf n ph a then 0 else pm (κ hx) y := by
  rcases h with h | h
  · rw [h, pm_emp]; split <;> split <;> rfl
  · have : HKnows Lf n tg hx a ↔ PhaseKnows Lf n ph a :=
      ⟨fun ⟨ph', h1, h2⟩ => by rw [h] at h1; cases h1; exact h2, fun h2 => ⟨ph, h, h2⟩⟩
    simp only [this]

open Classical in
/-- **A component's move keeps what the mover and the holders that do not know an access hold of
a cell from growing**, when the resources it moves keep the total (`hcons`), a hand-in of a mover
that knew the access makes the phase know it (`hsync`), and a take-out from a phase that knew it
makes the mover know it (`hleave`). -/
theorem flow_bound {Hx : Type} [DecidableEq Hx] {Lf : List (Ev E (Access Loc V Md))}
    {n n' : Nat} (hn : n ≤ n') {a : Nat} {y : Loc} {i : Tid}
    {l : List (Ev E (Access Loc V Md))} {A A' : List Hx} (hA : A.Nodup) (hA' : A'.Nodup)
    {tg tg' : Hx → Option Ph} {κ κ' : Hx → Res Blk Loc Cell Info}
    {ri ri' : Res Blk Loc Cell Info} (hfl : Flow tg tg' κ κ' ri ri' i l)
    (hrm : ∀ hx, hx ∈ A → hx ∉ A' → κ hx = Res.emp)
    (hadd : ∀ hx, hx ∈ A' → hx ∉ A → κ' hx = Res.emp)
    (hκA : ∀ hx, hx ∉ A → κ hx = Res.emp) (hκA' : ∀ hx, hx ∉ A' → κ' hx = Res.emp)
    (hcons : pm ri y + (A.map fun hx => pm (κ hx) y).sum =
      pm ri' y + (A'.map fun hx => pm (κ' hx) y).sum)
    (Ki Ki' : Prop) (hKK : Ki → Ki')
    (hsync : ∀ ph, (∃ pe, (i, pe) ∈ l ∧ pe.SyncOf ph) → Ki → PhaseKnows Lf n' ph a)
    (hleave : ∀ ph, (∃ pe, (i, pe) ∈ l ∧ pe.LeaveOf ph) → PhaseKnows Lf n ph a → Ki') :
    (if Ki' then 0 else pm ri' y) + HoldNeed Lf n' A' tg' κ' a y ≤
      (if Ki then 0 else pm ri y) + HoldNeed Lf n A tg κ a y := by
  unfold HoldNeed
  have hf0 : ∀ x, 0 ≤ (if HKnows Lf n tg x a then 0 else pm (κ x) y) := fun x => by
    split
    · exact Rat.le_refl
    · exact pm_nonneg _ _
  have hri0 := pm_nonneg ri y
  have hri0' := pm_nonneg ri' y
  cases hfl with
  | keep hr hall =>
    rw [hr]
    have hH := sum_le_of_on (f := fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y)
      (g := fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y) hA' hA
      (fun x _ _ => (hold_term_le hn (hall x)).1)
      (fun x hx hxA => by
        have := pm_emp (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) y
        rw [hadd x hx hxA]; split <;> grind)
      (fun x _ => hf0 x)
    have : (if Ki' then 0 else pm ri y) ≤ (if Ki then 0 else pm ri y) := by
      by_cases h1 : Ki
      · simp only [h1, hKK h1, ite_true]; exact Rat.le_refl
      · simp only [h1, ite_false]; split
        · exact pm_nonneg _ _
        · exact Rat.le_refl
    grind
  | give ph T d S S' hT hJi hS hS' hSd hout hin hin' hev =>
    -- split both sums at `T`
    have hs1 : (A.map fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum =
        ((A.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum +
        ((A.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum := sum_filter_split A _ _
    have hs2 : (A'.map fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum =
        ((A'.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum +
        ((A'.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum := sum_filter_split A' _ _
    have hp1 : (A.map fun x => pm (κ x) y).sum =
        ((A.filter fun x => decide (x ∈ T)).map fun x => pm (κ x) y).sum +
        ((A.filter fun x => !decide (x ∈ T)).map fun x => pm (κ x) y).sum := sum_filter_split A _ _
    have hp2 : (A'.map fun x => pm (κ' x) y).sum =
        ((A'.filter fun x => decide (x ∈ T)).map fun x => pm (κ' x) y).sum +
        ((A'.filter fun x => !decide (x ∈ T)).map fun x => pm (κ' x) y).sum :=
      sum_filter_split A' _ _
    have hAo := hA.filter (fun x => !decide (x ∈ T))
    have hAo' := hA'.filter (fun x => !decide (x ∈ T))
    have hO : ((A'.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum ≤
        ((A.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum :=
      sum_le_of_on hAo' hAo
        (fun x hx _ => (hold_term_le hn (hout x (by simpa using (List.mem_filter.mp hx).2))).1)
        (fun x hx hxA => by
          have hxT : x ∉ T := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          have := pm_emp (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) y
          rw [hadd x (List.mem_filter.mp hx).1 hxA']; split <;> grind)
        (fun x _ => hf0 x)
    have hPO1 : ((A'.filter fun x => !decide (x ∈ T)).map fun x => pm (κ' x) y).sum ≤
        ((A.filter fun x => !decide (x ∈ T)).map fun x => pm (κ x) y).sum :=
      sum_le_of_on hAo' hAo
        (fun x hx _ => by
          rw [(hold_term_le (Lf := Lf) (a := a) hn (hout x (by simpa using (List.mem_filter.mp
              hx).2))).2]
          exact Rat.le_refl)
        (fun x hx hxA => by
          have hxT : x ∉ T := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          rw [hadd x (List.mem_filter.mp hx).1 hxA', pm_emp]; exact Rat.le_refl)
        (fun x _ => pm_nonneg _ _)
    have hPO2 : ((A.filter fun x => !decide (x ∈ T)).map fun x => pm (κ x) y).sum ≤
        ((A'.filter fun x => !decide (x ∈ T)).map fun x => pm (κ' x) y).sum :=
      sum_le_of_on hAo hAo'
        (fun x hx _ => by
          rw [(hold_term_le (Lf := Lf) (a := a) hn (hout x (by simpa using (List.mem_filter.mp
              hx).2))).2]
          exact Rat.le_refl)
        (fun x hx hxA => by
          have hxT : x ∉ T := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A' := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          rw [hrm x (List.mem_filter.mp hx).1 hxA', pm_emp]; exact Rat.le_refl)
        (fun x _ => pm_nonneg _ _)
    have hI : ((A.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum =
        if PhaseKnows Lf n ph a then 0 else
          ((A.filter fun x => decide (x ∈ T)).map fun x => pm (κ x) y).sum := by
      rw [← sum_ite_const]
      congr 1
      exact List.map_congr_left fun x hx =>
        hold_term_ph (hin x (by simpa using (List.mem_filter.mp hx).2))
    have hI' : ((A'.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum =
        if PhaseKnows Lf n' ph a then 0 else
          ((A'.filter fun x => decide (x ∈ T)).map fun x => pm (κ' x) y).sum := by
      rw [← sum_ite_const]
      congr 1
      exact List.map_congr_left fun x hx =>
        hold_term_ph (hin' x (by simpa using (List.mem_filter.mp hx).2))
    have hd := pm_join hJi y
    have hd0 := pm_nonneg d y
    have hX0 := sum_nonneg (ids := A.filter fun x => decide (x ∈ T)) (f := fun x => pm (κ x) y)
      fun x _ => pm_nonneg _ _
    have hev' : pm d y = 0 ∨ (Ki → PhaseKnows Lf n' ph a) := by
      rcases hev with h | h
      · exact .inl (by rw [h]; exact pm_emp y)
      · exact .inr (hsync ph h)
    have hcons' : pm ri y + ((A.filter fun x => decide (x ∈ T)).map fun x => pm (κ x) y).sum =
        pm ri' y + ((A'.filter fun x => decide (x ∈ T)).map fun x => pm (κ' x) y).sum := by
      rw [hp1, hp2] at hcons; grind
    have hc := core_give Ki Ki' (PhaseKnows Lf n ph a) (PhaseKnows Lf n' ph a) hKK
      (fun h => h.mono hn) hri0' hX0 hd0 hd hcons' hev'
    rw [hs1, hs2, hI, hI']
    grind
  | take ph T d S S' hT hJi hS hS' hSd hout hin hin' hev =>
    have hs1 : (A.map fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum =
        ((A.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum +
        ((A.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum := sum_filter_split A _ _
    have hs2 : (A'.map fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum =
        ((A'.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum +
        ((A'.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum := sum_filter_split A' _ _
    have hp1 : (A.map fun x => pm (κ x) y).sum =
        ((A.filter fun x => decide (x ∈ T)).map fun x => pm (κ x) y).sum +
        ((A.filter fun x => !decide (x ∈ T)).map fun x => pm (κ x) y).sum := sum_filter_split A _ _
    have hp2 : (A'.map fun x => pm (κ' x) y).sum =
        ((A'.filter fun x => decide (x ∈ T)).map fun x => pm (κ' x) y).sum +
        ((A'.filter fun x => !decide (x ∈ T)).map fun x => pm (κ' x) y).sum :=
      sum_filter_split A' _ _
    have hAo := hA.filter (fun x => !decide (x ∈ T))
    have hAo' := hA'.filter (fun x => !decide (x ∈ T))
    have hO : ((A'.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum ≤
        ((A.filter fun x => !decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum :=
      sum_le_of_on hAo' hAo
        (fun x hx _ => (hold_term_le hn (hout x (by simpa using (List.mem_filter.mp hx).2))).1)
        (fun x hx hxA => by
          have hxT : x ∉ T := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          have := pm_emp (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) y
          rw [hadd x (List.mem_filter.mp hx).1 hxA']; split <;> grind)
        (fun x _ => hf0 x)
    have hPO1 : ((A'.filter fun x => !decide (x ∈ T)).map fun x => pm (κ' x) y).sum ≤
        ((A.filter fun x => !decide (x ∈ T)).map fun x => pm (κ x) y).sum :=
      sum_le_of_on hAo' hAo
        (fun x hx _ => by
          rw [(hold_term_le (Lf := Lf) (a := a) hn (hout x (by simpa using (List.mem_filter.mp
              hx).2))).2]
          exact Rat.le_refl)
        (fun x hx hxA => by
          have hxT : x ∉ T := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          rw [hadd x (List.mem_filter.mp hx).1 hxA', pm_emp]; exact Rat.le_refl)
        (fun x _ => pm_nonneg _ _)
    have hPO2 : ((A.filter fun x => !decide (x ∈ T)).map fun x => pm (κ x) y).sum ≤
        ((A'.filter fun x => !decide (x ∈ T)).map fun x => pm (κ' x) y).sum :=
      sum_le_of_on hAo hAo'
        (fun x hx _ => by
          rw [(hold_term_le (Lf := Lf) (a := a) hn (hout x (by simpa using (List.mem_filter.mp
              hx).2))).2]
          exact Rat.le_refl)
        (fun x hx hxA => by
          have hxT : x ∉ T := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A' := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          rw [hrm x (List.mem_filter.mp hx).1 hxA', pm_emp]; exact Rat.le_refl)
        (fun x _ => pm_nonneg _ _)
    have hI : ((A.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum =
        if PhaseKnows Lf n ph a then 0 else
          ((A.filter fun x => decide (x ∈ T)).map fun x => pm (κ x) y).sum := by
      rw [← sum_ite_const]
      congr 1
      exact List.map_congr_left fun x hx =>
        hold_term_ph (hin x (by simpa using (List.mem_filter.mp hx).2))
    have hI' : ((A'.filter fun x => decide (x ∈ T)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum =
        if PhaseKnows Lf n' ph a then 0 else
          ((A'.filter fun x => decide (x ∈ T)).map fun x => pm (κ' x) y).sum := by
      rw [← sum_ite_const]
      congr 1
      exact List.map_congr_left fun x hx =>
        hold_term_ph (hin' x (by simpa using (List.mem_filter.mp hx).2))
    have hd := pm_join hJi y
    have hd0 := pm_nonneg d y
    have hX0 := sum_nonneg (ids := A.filter fun x => decide (x ∈ T)) (f := fun x => pm (κ x) y)
      fun x _ => pm_nonneg _ _
    have hX0' := sum_nonneg (ids := A'.filter fun x => decide (x ∈ T)) (f := fun x => pm (κ' x) y)
      fun x _ => pm_nonneg _ _
    have hev' : pm d y = 0 ∨ (PhaseKnows Lf n ph a → Ki') := by
      rcases hev with h | h
      · exact .inl (by rw [h]; exact pm_emp y)
      · exact .inr (hleave ph h)
    have hcons' : pm ri y + ((A.filter fun x => decide (x ∈ T)).map fun x => pm (κ x) y).sum =
        pm ri' y + ((A'.filter fun x => decide (x ∈ T)).map fun x => pm (κ' x) y).sum := by
      rw [hp1, hp2] at hcons; grind
    have hc := core_take Ki Ki' (PhaseKnows Lf n ph a) (PhaseKnows Lf n' ph a) hKK
      (fun h => h.mono hn) hri0 hX0 hX0' hd0 hd hcons' hev'
    rw [hs1, hs2, hI, hI']
    grind
  | regroup Bs hr hUn hBs hout hin hin' =>
    rw [hr]
    have hf0' : ∀ x, 0 ≤ (if HKnows Lf n' tg' x a then 0 else pm (κ' x) y) := fun x => by
      split
      · exact Rat.le_refl
      · exact pm_nonneg _ _
    have hz : ∀ x, x ∉ A → (if HKnows Lf n tg x a then 0 else pm (κ x) y) = 0 := fun x hx => by
      rw [hκA x hx, pm_emp]; split <;> rfl
    have hz' : ∀ x, x ∉ A' → (if HKnows Lf n' tg' x a then 0 else pm (κ' x) y) = 0 :=
      fun x hx => by rw [hκA' x hx, pm_emp]; split <;> rfl
    have hs1 : (A.map fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum =
        ((A.filter fun x => decide (x ∈ Bs.flatMap Prod.snd)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum +
        ((A.filter fun x => !decide (x ∈ Bs.flatMap Prod.snd)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum := sum_filter_split A _ _
    have hs2 : (A'.map fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum =
        ((A'.filter fun x => decide (x ∈ Bs.flatMap Prod.snd)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum +
        ((A'.filter fun x => !decide (x ∈ Bs.flatMap Prod.snd)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum :=
      sum_filter_split A' _ _
    have hO : ((A'.filter fun x => !decide (x ∈ Bs.flatMap Prod.snd)).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum ≤
        ((A.filter fun x => !decide (x ∈ Bs.flatMap Prod.snd)).map
          fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum :=
      sum_le_of_on (hA'.filter _) (hA.filter _)
        (fun x hx _ => (hold_term_le hn (hout x (by simpa using (List.mem_filter.mp hx).2))).1)
        (fun x hx hxA => by
          have hxT : x ∉ Bs.flatMap Prod.snd := by simpa using (List.mem_filter.mp hx).2
          have hxA' : x ∉ A := fun h => hxA (List.mem_filter.mpr ⟨h, by simpa using hxT⟩)
          have := pm_emp (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) y
          rw [hadd x (List.mem_filter.mp hx).1 hxA']; split <;> grind)
        (fun x _ => hf0 x)
    have hI := sum_restrict (f := fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y) hA hUn
      hf0 hz
    have hI' := sum_restrict (f := fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y) hA'
      hUn hf0' hz'
    have hB : ((Bs.flatMap Prod.snd).map
          fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum ≤
        ((Bs.flatMap Prod.snd).map fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum := by
      rw [sum_flatMap, sum_flatMap]
      apply sum_mono
      intro B hBm
      obtain ⟨S, hS, hS'⟩ := hBs B hBm
      have e : (B.2.map fun x => pm (κ x) y).sum = (B.2.map fun x => pm (κ' x) y).sum := by
        rw [← hS.pm y, ← hS'.pm y]
      have e1 : (B.2.map fun x => if HKnows Lf n tg x a then 0 else pm (κ x) y).sum =
          if PhaseKnows Lf n B.1 a then 0 else (B.2.map fun x => pm (κ x) y).sum := by
        rw [← sum_ite_const]
        congr 1
        exact List.map_congr_left fun x hx => hold_term_ph (hin B hBm x hx)
      have e2 : (B.2.map fun x => if HKnows Lf n' tg' x a then 0 else pm (κ' x) y).sum =
          if PhaseKnows Lf n' B.1 a then 0 else (B.2.map fun x => pm (κ' x) y).sum := by
        rw [← sum_ite_const]
        congr 1
        exact List.map_congr_left fun x hx => hold_term_ph (hin' B hBm x hx)
      rw [e1, e2, ← e]
      have := sum_nonneg (ids := B.2) (f := fun x => pm (κ x) y) fun x _ => pm_nonneg _ _
      by_cases hP : PhaseKnows Lf n B.1 a
      · simp only [hP, hP.mono hn, ite_true]; exact Rat.le_refl
      · simp only [hP, ite_false]
        split
        · exact this
        · exact Rat.le_refl
    have hterm : (if Ki' then 0 else pm ri y) ≤ (if Ki then 0 else pm ri y) := by
      by_cases h1 : Ki
      · simp only [h1, hKK h1, ite_true]; exact Rat.le_refl
      · simp only [h1, ite_false]; split
        · exact pm_nonneg _ _
        · exact Rat.le_refl
    rw [hs1, hs2, hI, hI']
    grind

end FlowBound

end FVM.Memory.Binding

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section StepBar

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

open Classical in
/-- **A component's move keeps the race invariant with holders**, for a request the holders
account for: it logs no access, the others keep their parts, and the mover with the holders keep
what does not know an access from growing (`flow_bound`): the move keeps the total of the mover's
and the held parts, a hand-in of a mover that knew an access is a synchronising arrival after it
(`KnowsS.runHBS`), so the phase knows it, and a take-out from a phase that knew it is a leave of
it, after which the mover knows it (`knowsS_of_leave`). -/
theorem race_step_barK (HS : HoldSplit (ε := ε) (M := Access Loc V Md) K) (sp : PSpec p X K) {Sh :
    Loc → Prop}
    {gd : Loc → Loc} {po : POrc} {Lf L : List (Ev E (Access Loc V Md))} {k k' : Cfg σ μ E C R}
    {g : K.St} {rS c h : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    {κ : HS.Hx → Res Blk Loc Cell Info}
    (hk : PInvXK sp po g k rS c h ρ) (hκ : HS.Ok g k κ) (hJκ : JoinAll κ (HS.ids g k) h)
    (hinv : RaceInvS Sh gd Lf L.length (k.thr.map Thr.id) ρ rS (HS.ids g k) (HS.tag g k) κ)
    (hord : OrderedS Lf L.length) {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E (Access Loc V Md))} (hadm : HS.Adm r) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')))
    {t : List (Ev E (Access Loc V Md))} (ht : L ++ l ++ t = Lf) :
    ∃ (g' : K.St) (h' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info)
      (κ' : HS.Hx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS c h' ρ' ∧ HS.Ok g' k' κ' ∧ JoinAll κ' (HS.ids g' k') h' ∧
      RaceInvS Sh gd Lf (L ++ l).length (k'.thr.map Thr.id) ρ' rS (HS.ids g' k') (HS.tag g' k')
        κ' ∧
      OrderedS Lf (L ++ l).length := by
  haveI := HS.dec
  obtain ⟨g', h', ρ', κ', hk', hκ', hJ', hρo, hrm, hadd, hfl⟩ :=
    HS.move p sp po g k k' i th r l rS c h ρ κ hk hκ hJκ hadm hth hst hb
  obtain ⟨pe, st, rfl, hpe, -, -⟩ := Cfg.barMove_ok hb
  obtain ⟨hmem, hids, -, -⟩ := Cfg.barMove_keeps hth hb
  have hi := Cfg.mem_ids_of_get hth
  have hnd := hk.ids.nodup
  have hlen : (L ++ [(i, pe)]).length = L.length + 1 := by simp
  have hLf : Lf[L.length]? = some (i, pe) := by
    rw [getElem?_mid ht (Nat.le_refl _) (by simp)]; simp
  have hnm : ∀ q x w, L.length ≤ q → q < L.length + 1 → Lf[q]? ≠ some (x, PoolEv.mem w) := by
    intro q x w h1 h2 hq
    have : q = L.length := by omega
    subst this
    rw [hLf] at hq
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨-, rfl⟩ := hq
    simp [PoolEv.isBarOrRdv] at hpe
  refine ⟨g', h', ρ', κ', hk', hκ', hJ', ?_, ?_⟩
  · rw [hlen, hids]
    intro a x w y ha hw hy hSy
    have han : a < L.length := by
      rcases Nat.lt_or_ge a L.length with h1 | h1
      · exact h1
      · exact absurd hw (hnm a x w h1 ha)
    have hR := hinv a x w y han hw hy hSy
    have hcons : pm (ρ i) y + ((HS.ids g k).map fun hx => pm (κ hx) y).sum =
        pm (ρ' i) y + ((HS.ids g' k').map fun hx => pm (κ' hx) y).sum := by
      obtain ⟨bt, b, w0, hbt, hbh, hw0, hcw0⟩ := hk.sum
      obtain ⟨bt', b', w0', hbt', hbh', hw0', hcw0'⟩ := hk'.sum
      rw [hids] at hbt'
      rw [hmem] at hcw0'
      have e1 := pm_join hcw0 y; have e2 := pm_join hw0 y; have e3 := pm_join hbh y
      have e1' := pm_join hcw0' y; have e2' := pm_join hw0' y; have e3' := pm_join hbh' y
      have e4 := hbt.pm y; have e4' := hbt'.pm y
      have e5 := hJκ.pm y; have e5' := hJ'.pm y
      have s1 := sum_split hi hnd (fun j => pm (ρ j) y)
      have s2 := sum_split hi hnd (fun j => pm (ρ' j) y)
      have s3 : ((k.thr.map Thr.id).map fun j => if j = i then 0 else pm (ρ' j) y) =
          ((k.thr.map Thr.id).map fun j => if j = i then 0 else pm (ρ j) y) :=
        List.map_congr_left fun j _ => by
          by_cases hji : j = i
          · simp [hji]
          · simp only [hji, ite_false, hρo j hji]
      rw [s3] at s2
      grind
    have hfb := flow_bound (Lf := Lf) (n := L.length) (n' := L.length + 1) (Nat.le_succ _)
      (a := a) (y := y) (HS.nodup g k) (HS.nodup g' k') hfl hrm hadd
      (fun hx hn => HS.emp_out g k κ hx hκ hn) (fun hx hn => HS.emp_out g' k' κ' hx hκ' hn) hcons
      (KnowsS Lf L.length i a) (KnowsS Lf (L.length + 1) i a) (fun h => h.mono (Nat.le_succ _))
      (fun ph ⟨pe', hm, hs⟩ hK => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        exact ⟨L.length, i, pe', Nat.lt_succ_self _, hLf, hs,
          hK.runHBS (Nat.le_refl _) hLf (PoolEv.isOrd_of_syncOf hs)⟩)
      (fun ph ⟨pe', hm, hl⟩ hPK => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        exact knowsS_of_leave hPK (Nat.le_refl _) hLf hl)
    have hT : NeedT Lf (L.length + 1) (k.thr.map Thr.id) ρ' rS (gd y) a y ≤
        ((k.thr.map Thr.id).map fun j => if j = i then 0 else
          if KnowsS Lf L.length j a then 0 else pm (ρ j) y).sum +
        (if KnowsS Lf (L.length + 1) i a then 0 else pm (ρ' i) y) +
        (if PublishesS Lf L.length (gd y) a then 0 else pm rS y) := by
      unfold NeedT
      rw [sum_split hi hnd (fun j => if KnowsS Lf (L.length + 1) j a then 0 else pm (ρ' j) y)]
      have h1 : ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if KnowsS Lf (L.length + 1) j a then 0 else pm (ρ' j) y).sum ≤
          ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if KnowsS Lf L.length j a then 0 else pm (ρ j) y).sum := by
        apply sum_mono; intro j _
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false, hρo j hji]
          by_cases hK : KnowsS Lf L.length j a
          · simp [hK, hK.mono (Nat.le_succ L.length)]
          · simp only [hK, ite_false]
            split
            · exact pm_nonneg _ _
            · exact Rat.le_refl
      have h2 : (if PublishesS Lf (L.length + 1) (gd y) a then 0 else pm rS y) ≤
          (if PublishesS Lf L.length (gd y) a then 0 else pm rS y) := by
        by_cases hP : PublishesS Lf L.length (gd y) a
        · simp [hP, hP.mono (Nat.le_succ L.length)]
        · simp only [hP, ite_false]
          split
          · exact pm_nonneg _ _
          · exact Rat.le_refl
      grind
    have hTold : NeedT Lf L.length (k.thr.map Thr.id) ρ rS (gd y) a y =
        ((k.thr.map Thr.id).map fun j => if j = i then 0 else
          if KnowsS Lf L.length j a then 0 else pm (ρ j) y).sum +
        (if KnowsS Lf L.length i a then 0 else pm (ρ i) y) +
        (if PublishesS Lf L.length (gd y) a then 0 else pm rS y) := by
      unfold NeedT
      rw [sum_split hi hnd (fun j => if KnowsS Lf L.length j a then 0 else pm (ρ j) y)]
      grind
    have h0 := needT_nonneg (Lf := Lf) (n := L.length + 1) (ids := k.thr.map Thr.id) (ρ := ρ')
      (rS := rS) (l := gd y) (a := a) (y := y)
    have h0' := holdNeed_nonneg (Lf := Lf) (n := L.length + 1) (hids := HS.ids g' k')
      (tg := HS.tag g' k') (κ := κ') (a := a) (y := y)
    exact ⟨by grind, fun hW => by have := hR.2 hW; grind⟩
  · rw [hlen]
    exact hord.later (by intro q x w h1 h2; exact hnm q x w h1 h2)

end StepBar

/-! ## Along a run -/

section RaceInvRun

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **The race invariant with holders along a run**: every configuration a run reaches has named
parts satisfying the pool invariant, pieces over the live holders, and the race invariant with
holders at the run's length, and the run's conflicting accesses are ordered (`RunHBS`), when every
request a thread is blocked on at a configuration the run reaches is one the holders account for
(`hAdm`). -/
theorem race_invS (HS : HoldSplit (ε := ε) (M := Access Loc V Md) K) (sp : PSpec p X K) {Sh : Loc →
    Prop} {gd : Loc → Loc}
    (hG : sp.GuardedK Sh gd) {po : POrc} {g₀ : K.St} {k₀ : Cfg σ μ E C R}
    (hAdm : ∀ L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀) {Lf : List (Ev E (Access Loc V Md))}
    (hU : ∀ y, ¬ Sh y → UpdOnly Lf (gd y)) (hA : ∀ y, ¬ Sh y → AtomOnly Lf (gd y))
    (hSh : ∀ y, Sh y → AtomOnly Lf y)
    (hN : ∀ y, ¬ Sh y → ∀ a b, WritesNapart Lf (gd y) a b) {L : List (Ev E (Access Loc V Md))}
    {k : Cfg σ μ E C R} (hr : Reach p po k₀ L k) : L <+: Lf →
      ∃ (g : K.St) (rS c h : Res Blk Loc Cell Info) (ρ : Tid → Res Blk Loc Cell Info)
        (κ : HS.Hx → Res Blk Loc Cell Info),
        PInvXK sp po g k rS c h ρ ∧ HS.Ok g k κ ∧ JoinAll κ (HS.ids g k) h ∧
        RaceInvS Sh gd Lf L.length (k.thr.map Thr.id) ρ rS (HS.ids g k) (HS.tag g k) κ ∧
        OrderedS Lf L.length := by
  induction hr with
  | refl =>
    intro _
    obtain ⟨rS, c, h, ρ, hk⟩ := h₀.namedK
    obtain ⟨κ, hκ, hJ⟩ := HS.split g₀ k₀ h hk.ok hk.hold
    exact ⟨g₀, rS, c, h, ρ, κ, hk, hκ, hJ, fun a _ _ _ ha => absurd ha (Nat.not_lt_zero _),
      fun _ b _ _ _ _ _ hb => absurd hb (Nat.not_lt_zero _)⟩
  | @tail k k' L l' i hr' hs ih =>
    intro hpre
    obtain ⟨t, ht⟩ := hpre
    obtain ⟨g, rS, c, h, ρ, κ, hk, hκ, hJ, hinv, hord⟩ :=
      ih ⟨l' ++ t, by rw [← ht, List.append_assoc]⟩
    have hs' := hs
    cases hs.cases with
    | @step th cc l₁ nx s' hth hst hr1 hf =>
      obtain ⟨g', rS', c', ρ', hk', hg', hinv', hord'⟩ :=
        race_step_runK sp hG hNR hU hA hSh hN hr' hk hJ hinv hord hth hst hr1 hf rfl hs' ht
      have hbars : (k.after p i th l₁ s' nx).bars = k.bars := rfl
      have hkeep : HS.Ok g' (k.after p i th l₁ s' nx) κ ∧
          HS.ids g' (k.after p i th l₁ s' nx) = HS.ids g k ∧
          HS.tag g' (k.after p i th l₁ s' nx) = HS.tag g k := by
        rcases hg' with hgg | ⟨n, x, q, hgg⟩ <;> rw [hgg]
        · exact HS.keep_cfg g k _ κ hκ hbars
        · obtain ⟨h1, h2, h3⟩ := HS.keep_spawn g k i n x q κ hκ
          obtain ⟨h4, h5, h6⟩ := HS.keep_cfg _ k _ κ h1 hbars
          exact ⟨h4, h5.trans h2, h6.trans h3⟩
      obtain ⟨hκ', hid', htg'⟩ := hkeep
      exact ⟨g', rS', c', h, ρ', κ, hk', hκ', by rw [hid']; exact hJ,
        by rw [hid', htg']; exact hinv', hord'⟩
    | @join th u tj f v hth hst hu hus huj =>
      obtain ⟨ρ', hk', hinv', hord'⟩ := race_step_joinK sp hk hinv hord hth hst hu hus huj ht
      obtain ⟨h1, h2, h3⟩ := HS.keep_join g k i tj κ hκ
      obtain ⟨h4, h5, h6⟩ := HS.keep_cfg _ k (k.wake i tj th u (f v)) κ h1 rfl
      exact ⟨K.join g i tj, rS, c, h, ρ', κ, hk', h4, by rw [h5, h2]; exact hJ,
        by rw [h5, h6, h2, h3]; exact hinv', hord'⟩
    | @wake th q cc hth hst hq =>
      have hids : (k.unblock i th cc).thr.map Thr.id = k.thr.map Thr.id :=
        Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
      obtain ⟨h4, h5, h6⟩ := HS.keep_cfg g k (k.unblock i th cc) κ hκ rfl
      refine ⟨g, rS, c, h, ρ, κ, hk.step_wake sp hth hst hq, h4, by rw [h5]; exact hJ, ?_, ?_⟩
      · rw [List.append_nil, hids, h5, h6]; exact hinv
      · rw [List.append_nil]; exact hord
    | bar hth hst hb =>
      obtain ⟨g', h', ρ', κ', hk', hκ', hJ', hinv', hord'⟩ :=
        race_step_barK HS sp hk hκ hJ hinv hord (hAdm L k i _ _ hr' hth hst) hth hst hb ht
      exact ⟨g', rS, c, h', ρ', κ', hk', hκ', hJ', hinv', hord'⟩
    | @detach th u tj cc hth hst hu huj hud =>
      have hids : (k.detachT i tj th u cc).thr.map Thr.id = k.thr.map Thr.id :=
        Cfg.ids_detachT _ _ hth hu
      have hjn : Lf[L.length]? = some (i, PoolEv.detach tj) := by
        rw [getElem?_mid ht (Nat.le_refl _) (by simp)]; simp
      have hnm : ∀ q x w, L.length ≤ q → q < L.length + 1 →
          Lf[q]? ≠ some (x, PoolEv.mem w) := fun q x w h1 h2 hq => by
        have : q = L.length := by omega
        subst this; rw [hjn] at hq; cases hq
      have hlen : (L ++ [(i, PoolEv.detach tj)]).length = L.length + 1 := by simp
      obtain ⟨h1, h2, h3⟩ := HS.keep_detach g k i tj κ hκ
      obtain ⟨h4, h5, h6⟩ := HS.keep_cfg _ k (k.detachT i tj th u cc) κ h1
        (Cfg.detachT_bars _ _ _ _ _ _)
      refine ⟨K.detach g i tj, rS, c, h, ρ, κ, hk.step_detach sp hth hst hu huj hud, h4,
        by rw [h5, h2]; exact hJ, ?_, ?_⟩
      · rw [hids, hlen, h5, h6, h2, h3]; exact hinv.later (Nat.le_succ _) hnm
      · rw [hlen]; exact hord.later hnm

/-- **A program proved with the guard discipline at a component that holds resources orders its
conflicting accesses** (`PSpec.race_order` at `K`): in every run from a configuration satisfying
the pool invariant whose component moves are all of requests the holders account for (`hAdm`), of
two conflicting accesses the earlier happens before the later in the run-level order with barriers
and rendezvous (`RunHBS`). -/
theorem _root_.FVM.Concurrency.PSpec.race_orderK (HS : HoldSplit (ε := ε) (M := Access Loc V Md) K)
    {sp : PSpec p X K}
    {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.GuardedK Sh gd) {ms : Loc → Md → Prop} (hM : sp.GuardModesK Sh gd ms) {po : POrc}
    {g₀ : K.St} {k₀ kf : Cfg σ μ E C R}
    (hAdm : ∀ L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) :
    ∀ (a b : Nat) (x y : Tid) (w w' : Access Loc V Md), a < b →
      Lf[a]? = some (x, PoolEv.mem w) → Lf[b]? = some (y, PoolEv.mem w') → w.Conflict w' →
        RunHBS Lf a b := by
  have hall := Reach.mem_accessK sp (Φ := fun w => ∀ y, w.cell? = some y →
      (Sh y → w.isAtomic = true) ∧ ∀ z, ¬ Sh z → y = gd z → w.isWrite = true →
        w.isUpdate = true ∧ ms (gd z) w.mode)
    (fun i x P c o s h as a hpre l res s' hrun w hw y hy =>
      ⟨(hG.acc i x P c o s h as a hpre l res s' hrun w hw y hy).1, fun z hz hyz hW =>
        ⟨hG.upd i x P c o s h as a hpre l res s' hrun w hw z hz (hyz ▸ hy) hW,
          hM.wr i x P c o s h as a hpre l res s' hrun w hw z hz (hyz ▸ hy) hW⟩⟩) h₀ hr
  have hU : ∀ y, ¬ Sh y → UpdOnly Lf (gd y) := fun y hy r z w hr' hc hW =>
    ((hall z w (mem_of_getElem? hr') (gd y) hc).2 y hy rfl hW).1
  have hA : ∀ y, ¬ Sh y → AtomOnly Lf (gd y) := fun y hy r z w hr' hc =>
    (hall z w (mem_of_getElem? hr') (gd y) hc).1 (hG.gsh y hy)
  have hSh : ∀ y, Sh y → AtomOnly Lf y := fun y hy r z w hr' hc =>
    (hall z w (mem_of_getElem? hr') y hc).1 hy
  have hN : ∀ y, ¬ Sh y → ∀ a b, WritesNapart Lf (gd y) a b := fun y hy =>
    WritesNapart.of_modes (hM.nap (gd y)) fun r z w hr' hc hW =>
      ((hall z w (mem_of_getElem? hr') (gd y) hc).2 y hy rfl hW).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hord⟩ :=
    race_invS HS sp hG hAdm h₀ hNR hU hA hSh hN hr (List.prefix_refl Lf)
  intro a b x y w w' hab ha hb hc
  exact hord a b x y w w' hab (List.getElem?_eq_some_iff.mp hb).1 ha hb hc


end RaceInvRun

section GraphRaceK

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **A program proved with the guard discipline at a component that holds resources has
race-free graphs** (`PSpec.race_free_graph_modes` at `K`): for every run from a configuration
satisfying the pool invariant whose component moves are all of requests the holders account for
(`hAdm`), every graph whose events are the run's labelled events and whose updates read the last
write before them has no data race under RC11's happens-before and under SC's, the run-level
order with barriers and rendezvous being happens-before in the graph (`hb_of_runHBS`). -/
theorem _root_.FVM.Concurrency.PSpec.race_free_graph_modesK (HS : HoldSplit (ε := ε) (M := Access
    Loc V Md) K) (sp : PSpec p X K)
    {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.GuardedK Sh gd) {ms : Loc → Md → Prop} (hM : sp.GuardModesK Sh gd ms) {po : POrc}
    {g₀ : K.St} {k₀ kf : Cfg σ μ E C R}
    (hAdm : ∀ L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) := by
  have hord := sp.race_orderK HS hG hM hAdm h₀ hNR hr
  have hacc : ∀ e z, G.loc? e = some z → ∃ (q : Nat) (x : Tid) (acc : Access Loc V Md),
      Lf[q]? = some (x, PoolEv.mem acc) ∧ eidAt obs Lf q = e ∧ G.lab e = some acc.lab ∧
        acc.cell? = some z := by
    intro e z hz
    obtain ⟨la, hla, hlz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨q, x, ev, h1, h2, h3⟩ := exists_pos_of_lab hthr hla
    obtain ⟨acc, rfl, rfl⟩ := PoolEv.lab_loc h2 hlz
    exact ⟨q, x, acc, h1, h3, hla, by rw [← Access.lab_loc (O := O)]; exact hlz⟩
  have both : ∀ hb : Rel, (∀ a b, RunHBS Lf a b → hb (eidAt obs Lf a) (eidAt obs Lf b)) →
      ¬ G.Racy hb := by
    rintro hb hsub ⟨a', b', hne, ⟨z, hza, hzb⟩, hw, hat, hab, hba⟩
    obtain ⟨qa, xa, wa, ha1, ha2, ha3, ha4⟩ := hacc a' z hza
    obtain ⟨qb, xb, wb, hb1, hb2, hb3, hb4⟩ := hacc b' z hzb
    have hconf : wa.Conflict wb := by
      refine ⟨z, ha4, hb4, ?_, fun ⟨h1, h2⟩ => hat ⟨⟨_, ha3, ?_⟩, ⟨_, hb3, ?_⟩⟩⟩
      · rcases hw with ⟨l, hl, hlw⟩ | ⟨l, hl, hlw⟩
        · rw [ha3] at hl; cases hl; rw [Access.lab_isW] at hlw; exact .inl hlw
        · rw [hb3] at hl; cases hl; rw [Access.lab_isW] at hlw; exact .inr hlw
      · rw [Access.lab_md]; exact h1
      · rw [Access.lab_md]; exact h2
    rcases Nat.lt_trichotomy qa qb with hlt | heq | hgt
    · apply hab
      rw [← ha2, ← hb2]
      exact hsub _ _ (hord qa qb xa xb wa wb hlt ha1 hb1 hconf)
    · subst heq; exact hne (ha2.symm.trans hb2)
    · apply hba
      rw [← ha2, ← hb2]
      exact hsub _ _ (hord qb qa xb xa wb wa hgt hb1 ha1 hconf.symm)
  exact ⟨both _ fun a b h => (hb_of_runHBS hthr hn hrf hrs h).1,
    both _ fun a b h => (hb_of_runHBS hthr hn hrf hrs h).2⟩


/-- **And with the atomic accesses to each cell of one class, no apart race either**
(`PSpec.race_free_graph_atom` at `K`). -/
theorem _root_.FVM.Concurrency.PSpec.race_free_graph_atomK (HS : HoldSplit (ε := ε) (M := Access Loc
    V Md) K) (sp : PSpec p X K)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : sp.GuardedK Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (hA : sp.AtomInK ms)
    {po : POrc} {g₀ : K.St} {k₀ kf : Cfg σ μ E C R}
    (hAdm : ∀ L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    G.NoApartAtomics ∧
      (¬ G.Racy ((RC11.hb rs).den G) ∧ G.ApartFree ((RC11.hb rs).den G)) ∧
      (¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) ∧
        G.ApartFree ((SC.cat : Cat Md Loc V O).hb.den G)) := by
  have hnap : G.NoApartAtomics := noApartAtomics_of_log hthr hms (Reach.mem_accessK sp hA h₀ hr)
  obtain ⟨h1, h2⟩ :=
    sp.race_free_graph_modesK HS hG (hA.guardModes hG hms) hAdm h₀ hNR hr obs hn hthr hrf hrs
  exact ⟨hnap, ⟨h1, Graph.apartFree_of_not_racy h1 hnap⟩,
    ⟨h2, Graph.apartFree_of_not_racy h2 hnap⟩⟩

/-- **The SC graphs of a program proved with the guard discipline at a component that holds
resources have no race of either kind** (`PSpec.scRaceFreeA_modes` at `K`), for the label
functions `P` whose SC graphs the program's runs realize (`hreal`), at every oracle: the chain's
`hfree` (`Binding.safe_of_chain`). -/
theorem _root_.FVM.Concurrency.PSpec.scRaceFreeA_modesK (HS : HoldSplit (ε := ε) (M := Access Loc V
    Md) K) (sp : PSpec p X K)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : sp.GuardedK Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (hA : sp.AtomInK ms)
    {k₀ : Cfg σ μ E C R}
    (hAdm : ∀ po L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    (h₀ : ∀ po, ∃ g₀ : K.St, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hrs : RsChain rs)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.RaceFreeA rs := by
  intro H hP hW hc
  obtain ⟨po, l, hl, Lf, kf, n, hr, hn, hthr, hord⟩ := hreal H hP hW hc
  obtain ⟨g₀, hg⟩ := h₀ po
  have h := sp.race_free_graph_atomK HS hG hms hA (hAdm po) hg (hNR po) hr obs hn hthr
    (rfLast_of_lin hthr hn hW hl hord) hrs
  exact Graph.raceFreeA_iff.mpr ⟨h.2.1.1, h.2.1.2⟩

end GraphRaceK

end FVM.Memory.Binding

/-! ## The join permissions as a component with no holder -/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

section JoinHold

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type}

/-- **The join permissions hold nothing, so they have no holder**: no holder name, no live holder,
the empty resource held (`joinGhost_hold`), every request admitted. The moves' law holds with
nothing to show: at the join permissions a thread at a barrier request has the assertion `False`
(`PInv.no_bar_wait'`), so no configuration satisfying the invariant has one. -/
def joinHoldSplit : HoldSplit (ε := ε) (M := M)
    (joinGhost X : PGhost X σ μ E C R Blk Loc Cell Info) where
  Hx := Empty
  ids _ _ := []
  tag _ _ _ := none
  Ok _ _ _ := True
  Adm _ := True
  nodup _ _ := List.nodup_nil
  split _ _ _ _ hh := ⟨(fun e => nomatch e), trivial, hh⟩
  emp_of_none _ _ _ _ _ hx _ := nomatch hx
  emp_out _ _ _ hx _ _ := nomatch hx
  keep_cfg _ _ _ _ _ _ := ⟨trivial, rfl, rfl⟩
  keep_spawn _ _ _ _ _ _ _ _ := ⟨trivial, rfl, rfl⟩
  keep_join _ _ _ _ _ _ := ⟨trivial, rfl, rfl⟩
  keep_detach _ _ _ _ _ _ := ⟨trivial, rfl, rfl⟩
  move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk _ _ _ hth hst _ := (hk.pinv.no_bar_wait' hth hst).elim

end JoinHold

section JoinGuard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **The guard discipline at the join permissions is the one at the component**: the parts
before a step and the assertion after it are the same up to unfolding (`PrePartK`, `nxK` at
`joinGhost X`). -/
theorem _root_.FVM.Concurrency.PSpec.Guarded.toK {sp : PSpec p X} {Sh : Loc → Prop}
    {gd : Loc → Loc} (h : sp.Guarded Sh gd) : sp.GuardedK Sh gd where
  acc := h.acc
  gsh := h.gsh
  upd := h.upd
  take := h.take
  dep := h.dep

/-- **So are the guards' modes.** -/
theorem _root_.FVM.Concurrency.PSpec.GuardModes.toK {sp : PSpec p X} {Sh : Loc → Prop}
    {gd : Loc → Loc} {ms : Loc → Md → Prop} (h : sp.GuardModes Sh gd ms) :
    sp.GuardModesK Sh gd ms :=
  ⟨h.nap, h.wr⟩

/-- **The joinGhost race freedom from the generic one**: `PSpec.race_free_graph_modes`'s conclusion
through `PSpec.race_free_graph_modesK` at the join permissions with no holder
(`joinHoldSplit`), the guard discipline carried over (`PSpec.Guarded.toK`,
`PSpec.GuardModes.toK`). `LogicRace` proves the same conclusion on its own, by the same argument
at the join permissions; the two proofs stay apart so that `PSpec.race_free_graph_modes` keeps its
released statement. -/
theorem _root_.FVM.Concurrency.PSpec.race_free_graph_modes_of_K (sp : PSpec p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop}
    (hM : sp.GuardModes Sh gd ms) {po : POrc} {g₀ : Ghost X} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) :=
  sp.race_free_graph_modesK joinHoldSplit hG.toK hM.toK (fun _ _ _ _ _ _ _ _ => trivial) h₀ hNR
    hr obs hn hthr hrf hrs

end JoinGuard

end FVM.Memory.Binding
