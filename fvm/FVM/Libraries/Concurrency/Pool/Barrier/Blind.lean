import FVM.Libraries.Concurrency.Pool.Blind
import FVM.Libraries.Concurrency.Pool.Swap
import FVM.Libraries.Concurrency.Pool.Barrier.Indep

/-!
# The pool's runs re-ordered across barrier operations

The runs of a blind program under arbitrary continuation are closed under the re-orderings that
keep each thread's order (`arbSys`, `Pool.Blind`), which never exchange two moves at one barrier.
With the barrier's independence (`PoolEv.BarIndep`, `Pool.Barrier.Indep`) they are closed under
more (docs: pool, "Barrier operations that commute"):

* **Every move answers alike from configurations equal up to order** (`ArbMove.perm`): a step, a
  fault and an arbitrary move, from `Cfg.move_perm`.
* **Pool states alike up to order** (`PermEqv`): agreeing on every thread with a state whose
  barriers' arrivals and members gone are those of the other in another order. Every move respects
  it (`PermEqv.sim`).
* **The pool's runs as a system whose independent moves commute** (`blindSwapSys`): two moves are
  independent when they touch no common thread (`Apart blockAbout`) or are two threads' barrier
  moves whose events are independent (`BarPair`), the counts the arrivals name being on their
  events.
* **The barrier-interval reduction** (`blind_reduce`): in a run, an interleaving of two lists of
  moves, each move of the second independent of each of the first, can be replaced by the first
  list followed by the second, the run ending alike. Two threads' moves between two barriers,
  arrivals included, run one thread after the other, when their arrivals name one count and the
  threads touch no common thread otherwise; so do two threads' drops logged at one phase.
-/

namespace FVM.Concurrency

variable {σ μ ε E C R M : Type}

/-! ## Every move answers alike -/

/-- A move from a configuration equal up to order to another's start answers alike. -/
theorem move_perm_ret {p : Prog σ μ ε E C R M} {po : POrc} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {r : Except (Fault ε) Unit} (h : k.PermBars k')
    (hm : move p po k i = some (.ret l (r, k₁))) :
    ∃ k₁', move p po k' i = some (.ret l (r, k₁')) ∧ k₁.PermBars k₁' := by
  have hr := Cfg.move_perm (p := p) (po := po) h i
  rw [hm] at hr
  generalize move p po k' i = m' at hr ⊢
  cases hr with
  | some hP =>
    rename_i b
    rcases b with ⟨l', r', k₁'⟩ | s
    · obtain ⟨rfl, rfl, hP⟩ := hP
      exact ⟨k₁', rfl, hP⟩
    · exact hP.elim

/-- **An arbitrary step answers alike from configurations equal up to order.** -/
theorem ArbStep.perm {p : Prog σ μ ε E C R M} {po : POrc} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : k.PermBars k') (hs : ArbStep p po k i l k₁) :
    ∃ k₁', ArbStep p po k' i l k₁' ∧ k₁.PermBars k₁' := by
  cases hs with
  | any hg hnd ha =>
    have ha' := Cfg.answer_withBars k'.bars ha
    rw [← h.withBars] at ha'
    exact ⟨_, .any (by rw [h.get]; exact hg) hnd ha', h.setBars (Cfg.answer_bars ha)⟩
  | move hm =>
    obtain ⟨k₁', hm', hP⟩ := move_perm_ret h hm
    exact ⟨k₁', .move hm', hP⟩

/-- **Every move of arbitrary continuation answers alike from configurations equal up to
order**, with the same faults recorded. -/
theorem ArbMove.perm {p : Prog σ μ ε E C R M} {po : POrc} {k k' k₁ : Cfg σ μ E C R}
    {A A₁ : List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)} (h : k.PermBars k')
    (hm : ArbMove p po (k, A) i l (k₁, A₁)) :
    ∃ k₁', ArbMove p po (k', A) i l (k₁', A₁) ∧ k₁.PermBars k₁' := by
  cases hm with
  | step hnf hmo =>
    obtain ⟨k₁', hm', hP⟩ := move_perm_ret h hmo
    exact ⟨k₁', .step hnf hm', hP⟩
  | fault hk hnf hmf =>
    obtain ⟨k₁', hm', hP⟩ := move_perm_ret h hmf
    exact ⟨k₁', .fault hk hnf hm', hP⟩
  | arb hf ha =>
    obtain ⟨k₁', ha', hP⟩ := ArbStep.perm h ha
    exact ⟨k₁', .arb hf ha', hP⟩

/-! ## Pool states alike up to order -/

/-- **Two pool states alike up to order**: `s` agrees on every thread (`PAgree`) with a state whose
faults are `s'`'s and whose configuration is `s'`'s up to the order of its barriers' arrivals and
members gone (`Cfg.PermBars`). -/
def PermEqv (p : Prog σ μ ε E C R M) (s s' : Cfg σ μ E C R × List (Tid × Fault ε)) : Prop :=
  ∃ u : Cfg σ μ E C R, (∀ x, PAgree p s (u, s'.2) x) ∧ u.PermBars s'.1

/-- Equality up to order, then agreement, is agreement, then equality up to order. -/
theorem Cfg.PermBars.agrees {p : Prog σ μ ε E C R M} {k₁ k₂ k₃ : Cfg σ μ E C R}
    (h : k₁.PermBars k₂) (ha : ∀ x, Cfg.Agrees p k₂ k₃ x) :
    (∀ x, Cfg.Agrees p k₁ { k₃ with bars := k₁.bars } x) ∧
      ({ k₃ with bars := k₁.bars } : Cfg σ μ E C R).PermBars k₃ := by
  refine ⟨fun x => ⟨?_, rfl, ?_⟩, ⟨rfl, rfl, fun b => ?_, rfl⟩⟩
  · rw [Cfg.get_withBars, ← h.get]
    exact (ha x).1
  · show k₁.rdv? x = k₃.rdv? x
    rw [← (ha x).2.2]
    simp only [Cfg.rdv?, h.rdvs]
  · have e : ({ k₃ with bars := k₁.bars } : Cfg σ μ E C R).bar? b = k₁.bar? b := rfl
    rw [e, ← (ha b).2.1]
    exact h.bar b

namespace PermEqv

variable {p : Prog σ μ ε E C R M}

/-- A state is alike to itself. -/
theorem refl (s : Cfg σ μ E C R × List (Tid × Fault ε)) : PermEqv p s s :=
  ⟨s.1, fun _ => ⟨Cfg.Agrees.refl p _ _, fun _ => Iff.rfl⟩, .refl _⟩

/-- Agreement on every thread makes states alike. -/
theorem of_eqv {s s' : Cfg σ μ E C R × List (Tid × Fault ε)} (h : ∀ x, PAgree p s s' x) :
    PermEqv p s s' :=
  ⟨s'.1, h, .refl _⟩

/-- Likeness is symmetric. -/
theorem symm {s s' : Cfg σ μ E C R × List (Tid × Fault ε)} (h : PermEqv p s s') :
    PermEqv p s' s := by
  obtain ⟨u, ha, hP⟩ := h
  obtain ⟨hA, hB⟩ := hP.symm.agrees (p := p) (k₃ := s.1) fun x => (ha x).1.symm
  exact ⟨_, fun x => ⟨hA x, fun f => ((ha x).2 f).symm⟩, hB⟩

/-- Likeness is transitive. -/
theorem trans {s₁ s₂ s₃ : Cfg σ μ E C R × List (Tid × Fault ε)} (h₁ : PermEqv p s₁ s₂)
    (h₂ : PermEqv p s₂ s₃) : PermEqv p s₁ s₃ := by
  obtain ⟨u₁, ha₁, hP₁⟩ := h₁
  obtain ⟨u₂, ha₂, hP₂⟩ := h₂
  obtain ⟨hA, hB⟩ := hP₁.agrees (p := p) fun x => (ha₂ x).1
  exact ⟨_, fun x => ⟨(ha₁ x).1.trans (hA x), fun f => ((ha₁ x).2 f).trans ((ha₂ x).2 f)⟩,
    hB.trans hP₂⟩

end PermEqv

/-- **A move is possible from a state alike to its start**, and ends alike, for a blind program
whose hook can emit anything, from a state that keeps to the waits. -/
theorem PermEqv.sim {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {s s' t : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (hw : s.1.WaitsOk s.2) (he : PermEqv p s s') (hs : ArbMove p po s i l t) :
    ∃ t', ArbMove p po s' i l t' ∧ PermEqv p t t' := by
  obtain ⟨u, ha, hP⟩ := he
  obtain ⟨t₁, h₁, e₁⟩ := (arbSys p po hB hX).step_sim (s' := (u, s'.2)) hw hs ha
  obtain ⟨k₁, A₁⟩ := t₁
  obtain ⟨k₁', h', hP'⟩ := ArbMove.perm hP h₁
  exact ⟨(k₁', A₁), h', ⟨k₁, e₁, hP'⟩⟩

/-- **The states keep to the waits alike.** -/
theorem PermEqv.waitsOk {p : Prog σ μ ε E C R M} {s s' : Cfg σ μ E C R × List (Tid × Fault ε)}
    (hw : s.1.WaitsOk s.2) (he : PermEqv p s s') : s'.1.WaitsOk s'.2 := by
  obtain ⟨u, ha, hP⟩ := he
  have hu : u.WaitsOk s'.2 := Cfg.WaitsOk.agree (s' := (u, s'.2)) hw ha
  intro x th hx
  rw [hP.get] at hx
  exact hu x th hx

/-! ## The pool's runs as a system whose independent moves commute -/

/-- **Two moves of two threads whose single barrier events are independent**
(`PoolEv.BarIndep`). -/
def BarPair (a b : Tid × List (Ev E M)) : Prop :=
  ∃ i j d e, a = (i, [(i, d)]) ∧ b = (j, [(j, e)]) ∧ i ≠ j ∧ d.BarIndep e

/-- Whether a pool event is an arrival, a drop or a leave. -/
def PoolEv.isBarStep : PoolEv E M → Bool
  | .arrive .. | .drop .. | .leave .. => true
  | _ => false

/-- Independent barrier events are arrivals, drops or leaves. -/
theorem PoolEv.BarIndep.isBarStep {d e : PoolEv E M} (h : d.BarIndep e) :
    d.isBarStep = true ∧ e.isBarStep = true := by
  cases d <;> cases e <;> simp_all [PoolEv.BarIndep, PoolEv.isBarStep]

/-- A step's answer emits no arrival, drop or leave. -/
theorem Cfg.answer_not_barStep {p : Prog σ μ ε E C R M} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l₀ : List E} {x : Except ε (Next σ μ C R) × σ} {l : List (Ev E M)}
    {r : Except (Fault ε) Unit × Cfg σ μ E C R} (h : k.answer p i th l₀ x = .ret l r) :
    ∀ e ∈ l, e.2.isBarStep = false := by
  obtain ⟨_ | nx, s'⟩ := x
  · simp only [Cfg.answer, T.ret.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro e he
    simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at he
    rcases he with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl
  · simp only [Cfg.answer] at h
    split at h <;> simp only [T.ret.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;> intro e he <;>
      simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at he
    · rename_i f _
      rcases he with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | he
      · rfl
      · rfl
      · cases f <;> simp_all [Fault.evs, PoolEv.isBarStep]
    · rcases he with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | he
      · rfl
      · rfl
      · cases nx <;> simp_all [Next.evs, PoolEv.isBarStep]

/-- A barrier move that faults emits no arrival, drop or leave. -/
theorem Cfg.barMove_error_not_barStep {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {q : BarReq C} {l : List (Ev E M)} {f : Fault ε}
    (h : k.barMove i th q = some (.ret l (.error f, k₁))) : ∀ e ∈ l, e.2.isBarStep = false := by
  unfold Cfg.barMove at h
  cases q with
  | new => simp at h
  | arrive b key c opt =>
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [PoolEv.isBarStep]
    | some o =>
      cases ho : o.arrive i (opt.arr key) with
      | error w =>
        simp only [hb, ho, Option.some.injEq, T.ret.injEq] at h; obtain ⟨rfl, -⟩ := h
        simp [PoolEv.isBarStep]
      | ok o₁ => simp [hb, ho] at h
  | phase b n c =>
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      · split at h
        · simp only [Option.some.injEq, T.ret.injEq] at h; obtain ⟨rfl, -⟩ := h
          simp [PoolEv.isBarStep]
        · simp at h
  | drop b kd c =>
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [PoolEv.isBarStep]
    | some o =>
      cases ho : o.drop i with
      | error w =>
        simp only [hb, ho, Option.some.injEq, T.ret.injEq] at h; obtain ⟨rfl, -⟩ := h
        simp [PoolEv.isBarStep]
      | ok o₁ => simp [hb, ho] at h
  | test b sel f =>
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [PoolEv.isBarStep]
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [PoolEv.isBarStep]
      · simp at h
  | free b c =>
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [PoolEv.isBarStep]
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [PoolEv.isBarStep]
      · simp at h
  | rdv q =>
    obtain ⟨r, ⟨x, rfl⟩ | ⟨why, rfl⟩⟩ := Cfg.rdvMove_ev (q := q) h <;> simp [PoolEv.isBarStep]

/-- **A move whose one event is an arrival, a drop or a leave answers a barrier request**: a step's
answer and the other wake-ups emit no such event. -/
theorem move_barStep {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {d : PoolEv E M} {r : Except (Fault ε) Unit}
    (hm : move p po k i = some (.ret [(i, d)] (r, k₁))) (hd : d.isBarStep = true) :
    ∃ th q, k.get i = some th ∧ th.status = .blocked (.bar q) ∧
      k.barMove i th q = some (.ret [(i, d)] (r, k₁)) := by
  unfold move at hm
  cases hg : k.get i with
  | none => simp [hg] at hm
  | some th =>
    simp only [hg] at hm
    cases hs : th.status with
    | run c =>
      simp only [hs] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div st => simp [hr, Cfg.answerT] at hm
      | ret l x =>
        simp only [hr, Cfg.answerT, Option.some.injEq] at hm
        have := Cfg.answer_not_barStep hm (i, d) (List.mem_singleton_self _)
        rw [hd] at this
        cases this
    | done => simp [hs] at hm
    | blocked w =>
      simp only [hs] at hm
      cases w with
      | bar q => exact ⟨th, q, rfl, hs, hm⟩
      | _ =>
        exfalso
        simp only [Cfg.resume] at hm
        repeat' split at hm
        all_goals first
          | (simp at hm; done)
          | (simp only [Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq] at hm
             obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := hm
             simp [PoolEv.isBarStep] at hd)

/-- **A move of arbitrary continuation whose one event is an arrival, a drop or a leave answers a
barrier request without a fault**, recording no fault. -/
theorem ArbMove.barStep {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R}
    {A A₁ : List (Tid × Fault ε)} {i : Tid} {d : PoolEv E M}
    (hm : ArbMove p po (k, A) i [(i, d)] (k₁, A₁)) (hd : d.isBarStep = true) :
    ∃ th q, k.get i = some th ∧ th.status = .blocked (.bar q) ∧
      k.barMove (ε := ε) i th q = some (.ret [(i, d)] (.ok (), k₁)) ∧ A = A₁ := by
  cases hm with
  | step _ hmo =>
    obtain ⟨th, q, hg, hs, hb⟩ := move_barStep hmo hd
    exact ⟨th, q, hg, hs, hb, rfl⟩
  | fault _ _ hmf =>
    obtain ⟨th, q, -, -, hb⟩ := move_barStep hmf hd
    have := Cfg.barMove_error_not_barStep hb (i, d) (List.mem_singleton_self _)
    rw [hd] at this
    cases this
  | arb _ ha =>
    cases ha with
    | any _ _ hans =>
      have := Cfg.answer_not_barStep hans (i, d) (List.mem_singleton_self _)
      rw [hd] at this
      cases this
    | @move _ res _ hmv =>
      obtain ⟨th, q, hg, hs, hb⟩ := move_barStep hmv hd
      cases res with
      | ok u => exact ⟨th, q, hg, hs, hb, rfl⟩
      | error f =>
        have := Cfg.barMove_error_not_barStep hb (i, d) (List.mem_singleton_self _)
        rw [hd] at this
        cases this

/-- A barrier move that does not fault is a move of arbitrary continuation, of a thread that has
faulted or not. -/
theorem ArbMove.of_barMove {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R}
    {A : List (Tid × Fault ε)} {i : Tid} {th : Thr σ μ E C R} {q : BarReq C} {l : List (Ev E M)}
    (hg : k.get i = some th) (hs : th.status = .blocked (.bar q))
    (hb : k.barMove (ε := ε) i th q = some (.ret l (.ok (), k₁))) :
    ArbMove p po (k, A) i l (k₁, A) := by
  have hmv : move p po k i = some (.ret l (.ok (), k₁)) := by
    simp only [move, hg, hs, Cfg.resume]
    exact hb
  by_cases hf : ∃ f, (i, f) ∈ A
  · obtain ⟨f, hf⟩ := hf
    exact .arb hf (.move hmv)
  · exact .step (fun f hf' => hf ⟨f, hf'⟩) hmv

/-- A barrier move of thread `i` leaves every other thread's entry as it was. -/
theorem Cfg.barMove_get_ne {k k₁ : Cfg σ μ E C R} {i j : Tid} {th : Thr σ μ E C R}
    {q : BarReq C} {l : List (Ev E M)} {r : Except (Fault ε) Unit}
    (h : k.barMove i th q = some (.ret l (r, k₁))) (hti : th.id = i) (hj : j ≠ i) :
    k₁.get j = k.get j := by
  have hu : ∀ (k' : Cfg σ μ E C R) (th' : Thr σ μ E C R), th'.id = i →
      (k'.upd i th').get j = k'.get j := fun k' th' h' => Cfg.get_upd_ne k' h' hj
  unfold Cfg.barMove at h
  cases q with
  | new n s f eo =>
    simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact hu k _ hti
  | rdv q =>
    have h' : k.rdvMove i th q = some (.ret l (r, k₁)) := h
    cases q <;> simp only [Cfg.rdvMove] at h' <;> (repeat' split at h') <;>
      first
      | (simp at h'; done)
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h'
         obtain ⟨-, -, rfl⟩ := h'
         first | rfl | exact hu _ _ hti)
  | _ =>
    simp only at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
         obtain ⟨-, -, rfl⟩ := h
         first | rfl | exact hu _ _ hti)

/-- **The pool's runs under arbitrary continuation as a system whose independent moves commute**,
for a blind program whose hook can emit anything: states alike up to order (`PermEqv`); two moves
independent when they touch no common thread or are two threads' barrier moves whose events are
independent (`BarPair`); in the states that keep to the waits. -/
def blindSwapSys (p : Prog σ μ ε E C R M) (po : POrc) (hB : p.Blind) (hX : p.ExtFree) :
    SwapSys (Cfg σ μ E C R × List (Tid × Fault ε)) (Tid × List (Ev E M)) where
  step s mv t := ArbMove p po s mv.1 mv.2 t
  eqv := PermEqv p
  inv s := s.1.WaitsOk s.2
  indep a b := Apart blockAbout a b ∨ BarPair a b
  eqv_refl := PermEqv.refl
  eqv_trans := PermEqv.trans
  inv_step hi hs := (arbSys p po hB hX).inv_step hi hs
  inv_eqv hi he := PermEqv.waitsOk hi he
  sim hi he hs := PermEqv.sim hB hX hi he hs
  diamond := by
    intro s s₁ s₂ a b hi h₁ h₂ hd
    rcases hd with hd | ⟨i, j, d, e, rfl, rfl, hij, hI⟩
    · obtain ⟨s₁', s₂', h₁', h₂', he⟩ := (arbSys p po hB hX).toBlockSys.commute hi h₁ h₂ hd
      exact ⟨s₁', s₂', h₁', h₂', PermEqv.of_eqv he⟩
    · obtain ⟨k, A⟩ := s
      obtain ⟨k₁, A₁⟩ := s₁
      obtain ⟨k₂, A₂⟩ := s₂
      obtain ⟨hdi, hej⟩ := hI.isBarStep
      obtain ⟨thi, ri, hgi, hsi, hb₁, rfl⟩ := ArbMove.barStep h₁ hdi
      obtain ⟨thj, rj, hgj₁, hsj, hb₂, rfl⟩ := ArbMove.barStep h₂ hej
      have hgj : k.get j = some thj := by
        rw [← Cfg.barMove_get_ne hb₁ (Cfg.get_id hgi) (Ne.symm hij)]
        exact hgj₁
      obtain ⟨k₁', k₂', h₁', h₂', hP⟩ :=
        Cfg.barMove_indep hij (Cfg.get_id hgi) (Cfg.get_id hgj) hb₁ hb₂ hI
      have hgi' : k₁'.get i = some thi := by
        rw [Cfg.barMove_get_ne h₁' (Cfg.get_id hgj) hij]
        exact hgi
      exact ⟨(k₁', A), (k₂', A), ArbMove.of_barMove hgj hsj h₁', ArbMove.of_barMove hgi' hsi h₂',
        ⟨k₂, fun _ => ⟨Cfg.Agrees.refl p _ _, fun _ => Iff.rfl⟩, hP⟩⟩

/-- **The barrier-interval reduction**: in a run of the pool under arbitrary continuation, from a
state that keeps to the waits, an interleaving `W` of two lists of moves `P` and `Q`, each move of
`Q` independent of each move of `P` (`blindSwapSys`'s independence: about no common thread, or two
barrier moves whose events are independent), can be replaced by `P` followed by `Q`: the run ends
in a state alike up to the order of its barriers' arrivals and members gone. Taking for `P` and
`Q` two threads' moves between two barriers gives a run in which one thread runs after the other
there, their arrivals at a common barrier included, when those arrivals name one count. -/
theorem blind_reduce {p : Prog σ μ ε E C R M} {po : POrc} (hB : p.Blind) (hX : p.ExtFree)
    {s t : Cfg σ μ E C R × List (Tid × Fault ε)} {pre post P Q W : List (Tid × List (Ev E M))}
    (hw : s.1.WaitsOk s.2) (h : (blindSwapSys p po hB hX).Runs s (pre ++ W ++ post) t)
    (hM : Merge P Q W) (hI : ∀ a ∈ P, ∀ b ∈ Q, Apart blockAbout b a ∨ BarPair b a) :
    ∃ t', (blindSwapSys p po hB hX).Runs s (pre ++ (P ++ Q) ++ post) t' ∧ PermEqv p t t' :=
  (blindSwapSys p po hB hX).reorder
    (((hM.swapEqBy (I := (blindSwapSys p po hB hX).indep) hI).append_left pre).append_right
      post) hw h

end FVM.Concurrency
