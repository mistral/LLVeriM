import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Concurrency.Pool.Facets.Local

/-!
# The pool's runs with a fault are closed under facet re-orderings, for blind programs

`Pool.Blind` and the whole-move closure of `Pool.Replay` with facets for threads (`Pool.Facets`): a
detach of a thread by another one may change places with that thread's own events, which the
common-thread order (`SameCommon`) keeps (docs: pool, "Common-thread re-orderings").

**The pool as a system of moves local in facets** (`arbSysF`, a `MoveSysBy` over `Facet`): the moves
of arbitrary continuation (`ArbMove`), from configurations with the faults taken so far, that agree
on a facet as `Cfg.AgreesF` says, and on a thread's own facet also by the faults it took
(`PAgreeF`). A move depends only on the facets it touches and leaves the others as they were
(`ArbMove.locF`, `ArbMove.frameF`, from `move_local_ofF`, `move_frameF`). Its runs are those of
`arbSys` (`MoveSys.Runs.facets`, `MoveSysBy.Runs.threads`), since the moves are the same.

**The closures**, each the thread form with the facet relation:

* one event per move, on logs (`reinterleaveClosed_sameFacets`, as `reinterleaveClosed_sameCommon`):
  `ReinterleaveClosed SameFacets`, which gives `ReinterleaveClosed SameCommon`
  (`ReinterleaveClosed.sameCommon`);
* whole moves, under arbitrary continuation (`blockClosedF`, as `blockClosed`) and for the runs that
  end at their first fault (`stopBlockClosedF`, as `stopBlockClosed`):
  `BlockClosedBy SameFacetBlocks` and `StopBlockClosedBy SameFacetBlocks`, which give `BlockClosed`
  and `StopBlockClosed` (`BlockClosedBy.blockClosed`, `StopBlockClosedBy.stopBlockClosed`).

The keyed and re-labelled forms are in `Pool.Facets.Keyed`.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Moves of a blind program, by facets -/

/-- **A move depends only on the facets it touches**, for a blind program (`move_local` with
facets). -/
theorem move_localF {p : Prog σ μ ε E C R M} (hB : p.Blind) {po : POrc} {k k' k₁ : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : move p po k i = some (.ret l (res, k₁)))
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', move p po k' i = some (.ret l (res, k₁')) ∧
      ∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x := by
  obtain ⟨k₁', h1, h2, -⟩ := move_local_ofF (po' := po) (fun _ _ => True)
    (fun th th' c l₀ r s₁ _ _ he _ hr _ => by
      obtain ⟨r', s₁', hr', hrr, hss, hxx⟩ := hB.step i c (po.thr i) th.st k.mem k'.mem l₀ r s₁ hr
      refine ⟨r', s₁', ?_, hrr, hss, hxx, trivial⟩
      rw [show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
      exact hr') h hag hc
  exact ⟨k₁', h1, h2⟩

/-- **An arbitrary move leaves the facets it does not touch as they were.** -/
theorem ArbStep.frameF {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : ArbStep p po k i l k₁) (x : Facet) (hx : ¬ TouchesF i l x) :
    Cfg.AgreesF p k₁ k x := by
  cases h with
  | any hth _ ha => exact Cfg.answer_frameF hth ha x hx
  | move hm => exact move_frameF hm x hx

/-- **An arbitrary move depends only on the facets it touches**, for a blind program whose
memory-event hook can emit anything from anywhere (`ArbStep.loc` with facets). -/
theorem ArbStep.locF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k k' k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : ArbStep p po k i l k₁)
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x) :
    ∃ k₁', ArbStep p po k' i l k₁' ∧ ∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x := by
  have hi : Thr.OBEqv p (k.get i) (k'.get i) := (hag _ (touchesF_self i l)).1
  cases h with
  | @any th l₀ s₁ r _ res _ hth hnd ha =>
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    obtain ⟨m₁, hm₁⟩ := hX k'.mem (p.ext k.mem (p.L.get s₁))
    have hx : p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get (p.L.set m₁ s₁)) := by
      rw [p.L.get_set, hm₁]
    obtain ⟨k₁', ha', hag'⟩ :=
      Cfg.answer_localF hth hth' he (Prog.REqv.refl p r) (Prog.SEq.set p m₁ s₁) hx ha hag
    exact ⟨k₁', .any hth' (fun r' h' => hnd r' (he.status.trans h')) ha', hag'⟩
  | move hm =>
    obtain ⟨th, hth⟩ := Cfg.has_iff.mp (move_tags hm).1
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    by_cases hcond : ∃ q c, th.status = .blocked (.cond q c)
    · obtain ⟨q, c, hst⟩ := hcond
      have hm' := hm
      unfold FVM.Concurrency.move at hm'
      rw [hth] at hm'
      dsimp only at hm'
      rw [hst] at hm'
      dsimp only at hm'
      simp only [Cfg.resume] at hm'
      split at hm'
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm'
        obtain ⟨rfl, -, rfl⟩ := hm'
        obtain ⟨m₁, hm₁⟩ := hX k'.mem []
        refine ⟨k'.after p i th' [] (p.L.set m₁ th'.st) (.cont c),
          .any (l := []) (s' := p.L.set m₁ th'.st) (r := .ok (.cont c)) (res := .ok ()) hth'
            (fun r h' => by rw [← he.status, hst] at h'; cases h') ?_, ?_⟩
        · simp [Cfg.answer, Next.fault, Next.evs, tagEv, tagMem, tagAccs, p.L.get_set, hm₁]
        · intro x hx
          rcases hx with rfl | ⟨_, h, _⟩
          · refine ⟨?_, (hag _ (touchesF_self _ _)).2⟩
            rw [Cfg.get_unblock k c hth, Cfg.get_after p k' hth']
            simp only [↓reduceIte]
            exact .some ⟨he.id, he.st.trans (Prog.SEq.set p m₁ _), rfl, by simp [he.hist],
              he.kids⟩
          · cases h
      · cases hm'
    · obtain ⟨k₁', hm', hag'⟩ := move_localF hB hm hag (fun th₀ q c h hs => by
        rw [hth] at h; cases h; exact absurd ⟨q, c, hs⟩ hcond)
      exact ⟨k₁', .move hm', hag'⟩

/-! ## The pool under arbitrary continuation, local in facets -/

/-- **Two pool states agree on facet `x`**: the configurations agree on it (`Cfg.AgreesF`), and on a
thread's own facet the thread has taken the same faults. -/
def PAgreeF (p : Prog σ μ ε E C R M) (s s' : Cfg σ μ E C R × List (Tid × Fault ε)) : Facet → Prop
  | .own x => Cfg.AgreesF p s.1 s'.1 (.own x) ∧ ∀ f, (x, f) ∈ s.2 ↔ (x, f) ∈ s'.2
  | .claim x => Cfg.AgreesF p s.1 s'.1 (.claim x)

theorem PAgreeF.agreesF {p : Prog σ μ ε E C R M} {s s' : Cfg σ μ E C R × List (Tid × Fault ε)} :
    ∀ {x}, PAgreeF p s s' x → Cfg.AgreesF p s.1 s'.1 x
  | .own _, h => h.1
  | .claim _, h => h

/-- Two states that agree on a facet, with faults that agree on its thread when it is an own
facet. -/
theorem PAgreeF.mk {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {A A' : List (Tid × Fault ε)}
    {x : Facet} (h : Cfg.AgreesF p k k' x) (hf : ∀ y, x = .own y → ∀ f, (y, f) ∈ A ↔ (y, f) ∈ A') :
    PAgreeF p (k, A) (k', A') x := by
  cases x with
  | own y => exact ⟨h, hf y rfl⟩
  | claim y => exact h

theorem PAgreeF.refl (p : Prog σ μ ε E C R M) (s : Cfg σ μ E C R × List (Tid × Fault ε)) :
    ∀ x, PAgreeF p s s x
  | .own _ => ⟨Cfg.AgreesF.refl p _ _, fun _ => Iff.rfl⟩
  | .claim t => show Cfg.AgreesF p s.1 s.1 (.claim t) from Cfg.AgreesF.refl p _ _

theorem PAgreeF.symm {p : Prog σ μ ε E C R M} {s s' : Cfg σ μ E C R × List (Tid × Fault ε)} :
    ∀ {x}, PAgreeF p s s' x → PAgreeF p s' s x
  | .own _, h => ⟨h.1.symm, fun f => (h.2 f).symm⟩
  | .claim t, h => show Cfg.AgreesF p s'.1 s.1 (.claim t) from
    Cfg.AgreesF.symm (show Cfg.AgreesF p s.1 s'.1 (.claim t) from h)

theorem PAgreeF.trans {p : Prog σ μ ε E C R M} {s₁ s₂ s₃ : Cfg σ μ E C R × List (Tid × Fault ε)} :
    ∀ {x}, PAgreeF p s₁ s₂ x → PAgreeF p s₂ s₃ x → PAgreeF p s₁ s₃ x
  | .own _, h₁, h₂ => ⟨h₁.1.trans h₂.1, fun f => (h₁.2 f).trans (h₂.2 f)⟩
  | .claim t, h₁, h₂ => show Cfg.AgreesF p s₁.1 s₃.1 (.claim t) from
    Cfg.AgreesF.trans (show Cfg.AgreesF p s₁.1 s₂.1 (.claim t) from h₁)
      (show Cfg.AgreesF p s₂.1 s₃.1 (.claim t) from h₂)

/-- **Agreeing on a thread is agreeing on both its facets.** -/
theorem PAgree.pAgreeF {p : Prog σ μ ε E C R M} {s s' : Cfg σ μ E C R × List (Tid × Fault ε)}
    {t : Tid} (h : PAgree p s s' t) : ∀ x, x.tid = t → PAgreeF p s s' x
  | .own t, rfl => ⟨h.1.agreesF (.own t) rfl, h.2⟩
  | .claim t, rfl => show Cfg.AgreesF p s.1 s'.1 (.claim t) from h.1.agreesF (.claim t) rfl

/-- **Agreeing on both facets of a thread is agreeing on it.** -/
theorem PAgree.of_pAgreeF {p : Prog σ μ ε E C R M} {s s' : Cfg σ μ E C R × List (Tid × Fault ε)}
    {t : Tid} (ho : PAgreeF p s s' (.own t)) (hc : PAgreeF p s s' (.claim t)) : PAgree p s s' t :=
  ⟨Cfg.agrees_of_agreesF ho.1 hc, ho.2⟩

/-- **A move leaves the facets it does not touch as they were**, faults included. -/
theorem ArbMove.frameF {p : Prog σ μ ε E C R M} {po : POrc}
    {s s₁ : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (h : ArbMove p po s i l s₁) (x : Facet) (hx : ¬ TouchesF i l x) : PAgreeF p s₁ s x := by
  have hxi : x ≠ .own i := fun e => hx (e ▸ touchesF_self i l)
  cases h with
  | step _ hs => exact PAgreeF.mk (move_frameF hs x hx) fun _ _ _ => Iff.rfl
  | fault _ _ he =>
    refine PAgreeF.mk (move_frameF he x hx) fun y hy g => ?_
    have hyi : y ≠ i := fun e => hxi (by rw [hy, e])
    simp [hyi]
  | arb _ ha => exact PAgreeF.mk (ha.frameF x hx) fun _ _ _ => Iff.rfl

/-- **A move depends only on the facets it touches**, faults included, for a blind program whose
memory-event hook can emit anything from anywhere, from a configuration that keeps to the waits. -/
theorem ArbMove.locF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {s s₁ s' : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (hw : s.1.WaitsOk s.2) (h : ArbMove p po s i l s₁)
    (hag : ∀ x, TouchesF i l x → PAgreeF p s s' x) :
    ∃ s₁', ArbMove p po s' i l s₁' ∧ ∀ x, TouchesF i l x → PAgreeF p s₁ s₁' x := by
  obtain ⟨k', A'⟩ := s'
  have hagk : ∀ x, TouchesF i l x → Cfg.AgreesF p s.1 k' x := fun x hx => (hag x hx).agreesF
  have hfi : ∀ f, (i, f) ∈ s.2 ↔ (i, f) ∈ A' := (hag (.own i) (touchesF_self i l)).2
  -- the faults of a touched thread, before the move
  have hfx : ∀ x, TouchesF i l x → ∀ y, x = .own y → ∀ f, (y, f) ∈ s.2 ↔ (y, f) ∈ A' := by
    rintro x hx y rfl f
    exact (hag _ hx).2 f
  obtain ⟨k, A⟩ := s
  cases h with
  | step hnf hs =>
    obtain ⟨k₁', hs', hag'⟩ :=
      move_localF hB hs hagk (fun th q c hth hst => (hw i th hth).1 q c hst hnf)
    exact ⟨(k₁', A'), .step (fun f hf => hnf f ((hfi f).mpr hf)) hs',
      fun x hx => PAgreeF.mk (hag' x hx) (hfx x hx)⟩
  | @fault _ _ _ _ _ f hk hnf he =>
    obtain ⟨k₁', he', hag'⟩ :=
      move_localF hB he hagk (fun th q c hth hst => (hw i th hth).1 q c hst hnf)
    refine ⟨(k₁', (i, f) :: A'), .fault hk (fun g hg => hnf g ((hfi g).mpr hg)) he',
      fun x hx => PAgreeF.mk (hag' x hx) fun y hy g => ?_⟩
    simp only [List.mem_cons, hfx x hx y hy g]
  | @arb _ _ _ _ _ f hf ha =>
    obtain ⟨k₁', ha', hag'⟩ := ha.locF hB hX hagk
    exact ⟨(k₁', A'), .arb ((hfi f).mp hf) ha', fun x hx => PAgreeF.mk (hag' x hx) (hfx x hx)⟩

/-- **The pool under arbitrary continuation, as a system of moves local in facets**, for a blind
program whose memory-event hook can emit anything from anywhere (`arbSys` with facets for threads):
states are configurations with the faults taken so far, agreeing on a facet as `PAgreeF` says,
keeping to the waits (`Cfg.WaitsOk`). -/
def arbSysF (p : Prog σ μ ε E C R M) (po : POrc) (hB : p.Blind) (hX : p.ExtFree) :
    MoveSysBy (Cfg σ μ E C R × List (Tid × Fault ε)) E M Facet where
  about := aboutF
  home := Facet.own
  about_home := aboutF_own_tag
  step := ArbMove p po
  agree := PAgreeF p
  inv s := s.1.WaitsOk s.2
  agree_refl := PAgreeF.refl p
  agree_symm h := PAgreeF.symm h
  agree_trans h₁ h₂ := PAgreeF.trans h₁ h₂
  inv_step hw h := h.waitsOk hB hw
  inv_agree hw h := hw.agree fun x => PAgree.of_pAgreeF (h (.own x)) (h (.claim x))
  tags h := h.tags
  frame h := h.frameF
  loc hw h hag := h.locF hB hX hw hag

/-- **The runs of the thread system are the runs of the facet system**: the same moves. -/
theorem MoveSys.Runs.facets {p : Prog σ μ ε E C R M} {hB : p.Blind} {hX : p.ExtFree} {po : POrc}
    {s t : Cfg σ μ E C R × List (Tid × Fault ε)} {ms : List (Tid × List (Ev E M))}
    (h : (arbSys p po hB hX).Runs s ms t) : (arbSysF p po hB hX).Runs s ms t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

/-- **The runs of the facet system are the runs of the thread system.** -/
theorem MoveSysBy.Runs.threads {p : Prog σ μ ε E C R M} {hB : p.Blind} {hX : p.ExtFree}
    {po : POrc} {s t : Cfg σ μ E C R × List (Tid × Fault ε)} {ms : List (Tid × List (Ev E M))}
    (h : (arbSysF p po hB hX).Runs s ms t) : (arbSys p po hB hX).Runs s ms t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

/-- States that agree on every thread agree on every facet. -/
theorem MoveSys.Eqv.facets {p : Prog σ μ ε E C R M} {hB : p.Blind} {hX : p.ExtFree} {po : POrc}
    {s t : Cfg σ μ E C R × List (Tid × Fault ε)} (h : (arbSys p po hB hX).Eqv s t) :
    (arbSysF p po hB hX).Eqv s t :=
  fun x => (h x.tid).pAgreeF x rfl

/-- States that agree on every facet agree on every thread. -/
theorem MoveSysBy.Eqv.threads {p : Prog σ μ ε E C R M} {hB : p.Blind} {hX : p.ExtFree}
    {po : POrc} {s t : Cfg σ μ E C R × List (Tid × Fault ε)} (h : (arbSysF p po hB hX).Eqv s t) :
    ∀ x, PAgree p s t x :=
  fun x => PAgree.of_pAgreeF (h (.own x)) (h (.claim x))

/-! ## The closures -/

/-- **A run of arbitrary continuation is re-ordered keeping each facet's order** as a run with the
faults it has, for a blind program with one event per step and a free hook, from a configuration
that keeps to the waits: the configuration reached agrees on every thread
(`PostUB.Reach.reorder` with facets). -/
theorem PostUB.Reach.reorderF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) {po : POrc} {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {L : List (Ev E M)} {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)}
    (hr : PostUB.Reach .arb p po k₀ L k A) {L' : List (Ev E M)} (hsc : SameFacets L L') :
    ∃ k' A', PostUB.Reach .arb p po k₀ L' k' A' ∧ k.WaitsOk A ∧ ∀ x, PAgree p (k, A) (k', A') x := by
  obtain ⟨ms, hms, hl⟩ := PostUB.Reach.runs hB hX hr
  obtain ⟨ms₁, t₁, h₁, hl₁, hn₁, e₁⟩ := ArbMove.normalize hB hX h1 hw hms
  obtain ⟨ms₂, t₂, h₂, hl₂, e₂⟩ := MoveSysBy.reorder (Y := arbSysF p po hB hX) L'
    (show (arbSysF p po hB hX).inv (k₀, []) from hw) h₁.facets
    hn₁ (by rw [hl₁, hl]; exact hsc)
  have hr₂ := h₂.threads.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  rw [List.nil_append, hl₂] at hr₂
  exact ⟨t₂.1, t₂.2, hr₂, hms.inv hw, MoveSysBy.Eqv.threads (e₁.facets.trans e₂)⟩

/-- **The pool's runs with a `ub` fault are closed under facet re-orderings** (`SameFacets`), for a
program as in `reinterleaveClosed_sameCommon`: blind, one event per step, a free hook, silent
thread errors other than undefined behaviour, from a configuration that keeps to the waits, whose
runs have no join or barrier fault of a kind other than `ub` after a `ub` fault
(`NoPoolEndAfterUB`). A detach of a thread by another one may change places with that thread's own
events. -/
theorem reinterleaveClosed_sameFacets {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) (hq : p.QuietEnds) {po : POrc} {k₀ : Cfg σ μ E C R}
    (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) (hxo : NoPoolEndAfterUB p po k₀) :
    ReinterleaveClosed (ε := ε) SameFacets p po k₀ := by
  intro L L' i f hf hrun hsc
  obtain ⟨A, har, hiA⟩ := hrun
  cases har with
  | reach hr =>
    obtain ⟨k', A', hr', -, he⟩ := PostUB.Reach.reorderF hB hX h1 hw hr hsc
    exact ⟨i, f, hf, A', .reach hr', ((he i).2 f).mp hiA⟩
  | @ends l l' k k₁ A₀ j g hr hnf he =>
    by_cases hg : g.kind p.kind p.poolKinds = .ub
    · obtain ⟨k', A', hr', -, hag⟩ :=
        PostUB.Reach.reorderF hB hX h1 hw (.fault rfl hg hr hnf he) hsc
      exact ⟨i, f, hf, A', .reach hr', ((hag i).2 f).mp hiA⟩
    · have hl' : l' = [] := hq.moveFault he hg fun hne =>
        (hxo l k A₀ j l' g k₁ hr (ne_nil_of_ub hf hg hiA) hnf hne hg he).elim
      subst hl'
      rw [List.append_nil] at hsc
      obtain ⟨k', A', hr', hwk, hag⟩ := PostUB.Reach.reorderF hB hX h1 hw hr hsc
      -- the faulting move, from the configuration the re-ordering reaches
      obtain ⟨k₁', he', -⟩ := move_local hB he (fun t _ => (hag t).1)
        (fun th q c hth hst => (hwk j th hth).1 q c hst hnf)
      have hnf' : ∀ g', (j, g') ∉ A' := fun g' h => hnf g' (((hag j).2 g').mpr h)
      have hmem : (i, f) ∈ (j, g) :: A' := by
        rcases List.mem_cons.mp hiA with h | h
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (((hag i).2 f).mp h)
      refine ⟨i, f, hf, (j, g) :: A', ?_, hmem⟩
      have := ArbRun.ends hr' hnf' he'
      rwa [List.append_nil] at this

/-- **Truncation and arbitrary continuation report the same undefined behaviour** on a model
prefix-reachable by facet re-orderings, for a program as in `reinterleaveClosed_sameFacets`. -/
theorem rules_coincide_blindF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) (hq : p.QuietEnds) {po : POrc} {k₀ : Cfg σ μ E C R}
    (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) (hxo : NoPoolEndAfterUB p po k₀)
    {Mdl : RunModel (Ev E M)} (hM : PrefixReachableBy SameFacets fun L => Mdl (.fin L)) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ :=
  rules_coincide' hM (reinterleaveClosed_sameFacets hB hX h1 hq hw hxo)

/-- **A run of arbitrary continuation re-ordered by whole moves keeping each facet's order**: its
moves, every facet re-ordering of which (`SameFacetBlocks`) is a run with the faults it has
(`PostUB.Reach.reorderB` with facets). -/
theorem PostUB.Reach.reorderBF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) {L : List (Ev E M)}
    {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)} (hr : PostUB.Reach .arb p po k₀ L k A) :
    ∃ ms, (arbSys p po hB hX).Runs (k₀, []) ms (k, A) ∧ logOf ms = L ∧
      ∀ ms', SameFacetBlocks ms ms' → ∃ k' A', PostUB.Reach .arb p po k₀ (logOf ms') k' A' ∧
        k.WaitsOk A ∧ ∀ x, PAgree p (k, A) (k', A') x := by
  obtain ⟨ms, hms, hl⟩ := PostUB.Reach.runs hB hX hr
  refine ⟨ms, hms, hl, fun ms' hs => ?_⟩
  obtain ⟨t₂, h₂, e₂⟩ := MoveSysBy.reorderB (Y := arbSysF p po hB hX) ms'
    (show (arbSysF p po hB hX).inv (k₀, []) from hw) hms.facets hs
  have hr₂ := h₂.threads.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  rw [List.nil_append] at hr₂
  exact ⟨t₂.1, t₂.2, hr₂, hms.inv hw, MoveSysBy.Eqv.threads e₂⟩

/-- **The pool's runs with a `ub` fault are closed under facet re-orderings of their moves**
(`BlockClosedBy SameFacetBlocks`), for a program as in `blockClosed`: blind, a free hook, silent
thread errors other than undefined behaviour, from a configuration that keeps to the waits, whose
runs have no join or barrier fault of a kind other than `ub` after a `ub` fault
(`NoPoolEndAfterUB`). The decomposition is the run's moves; `BlockClosedBy.blockClosed` gives
`blockClosed`'s statement. -/
theorem blockClosedF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) (hq : p.QuietEnds)
    {po : POrc} {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    (hxo : NoPoolEndAfterUB p po k₀) :
    BlockClosedBy (ε := ε) SameFacetBlocks
      (fun ms => ∃ t, (arbSys p po hB hX).Runs (k₀, []) ms t) p po k₀ := by
  intro L i f hf hrun
  obtain ⟨A, har, hiA⟩ := hrun
  cases har with
  | reach hr =>
    obtain ⟨ms, hms, hl, hcl⟩ := PostUB.Reach.reorderBF hB hX hw hr
    refine ⟨ms, hl, ⟨_, hms⟩, fun ms' hs => ?_⟩
    obtain ⟨k', A', hr', -, he⟩ := hcl ms' hs
    exact ⟨i, f, hf, A', .reach hr', ((he i).2 f).mp hiA⟩
  | @ends l l' k k₁ A₀ j g hr hnf he =>
    by_cases hg : g.kind p.kind p.poolKinds = .ub
    · obtain ⟨ms, hms, hl, hcl⟩ := PostUB.Reach.reorderBF hB hX hw (.fault rfl hg hr hnf he)
      refine ⟨ms, hl, ⟨_, hms⟩, fun ms' hs => ?_⟩
      obtain ⟨k', A', hr', -, hag⟩ := hcl ms' hs
      exact ⟨i, f, hf, A', .reach hr', ((hag i).2 f).mp hiA⟩
    · have hl' : l' = [] := hq.moveFault he hg fun hne =>
        (hxo l k A₀ j l' g k₁ hr (ne_nil_of_ub hf hg hiA) hnf hne hg he).elim
      subst hl'
      obtain ⟨ms, hms, hl, hcl⟩ := PostUB.Reach.reorderBF hB hX hw hr
      refine ⟨ms, by rw [hl, List.append_nil], ⟨_, hms⟩, fun ms' hs => ?_⟩
      obtain ⟨k', A', hr', hwk, hag⟩ := hcl ms' hs
      -- the faulting move, from the configuration the re-ordering reaches
      obtain ⟨k₁', he', -⟩ := move_local hB he (fun t _ => (hag t).1)
        (fun th q c hth hst => (hwk j th hth).1 q c hst hnf)
      have hnf' : ∀ g', (j, g') ∉ A' := fun g' h => hnf g' (((hag j).2 g').mpr h)
      have hmem : (i, f) ∈ (j, g) :: A' := by
        rcases List.mem_cons.mp hiA with h | h
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (((hag i).2 f).mp h)
      refine ⟨i, f, hf, (j, g) :: A', ?_, hmem⟩
      have := ArbRun.ends hr' hnf' he'
      rwa [List.append_nil] at this

/-- **The pool's runs that end at their first fault, a `ub` one, are closed under facet
re-orderings of their moves** into runs of arbitrary continuation (`StopBlockClosedBy
SameFacetBlocks`), for a blind program with a free hook, from a configuration that keeps to the
waits (`stopBlockClosed` with facets). -/
theorem stopBlockClosedF {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) :
    StopBlockClosedBy (ε := ε) SameFacetBlocks (StopMoves p po k₀) p po k₀ := by
  intro L i f hf hrun
  obtain ⟨ms, hms, rfl⟩ := hrun.stopMoves hf
  refine ⟨ms, rfl, hms, fun ms' hs => ?_⟩
  obtain ⟨k', j, g, hg, hr⟩ := hms.arbRuns hB hX
  obtain ⟨t₂, h₂, e₂⟩ := MoveSysBy.reorderB (Y := arbSysF p po hB hX) ms'
    (show (arbSysF p po hB hX).inv (k₀, []) from hw) hr.facets hs
  have hr₂ := h₂.threads.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  rw [List.nil_append] at hr₂
  exact ⟨j, g, hg, t₂.2, .reach hr₂, (((e₂ (.own j)).2 g).mp (List.mem_singleton_self _))⟩

end FVM.Concurrency
