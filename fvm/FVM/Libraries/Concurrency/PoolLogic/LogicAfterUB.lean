import FVM.Libraries.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.Pool.LetterFirst

/-!
# The pool's program logic against the judgements with silenced threads

The pool logic against the judgements with silenced threads of `Pool.LetterFirst` (docs: pool
logic, "Judgements after undefined behaviour"; pool, "Runs with silenced threads"); the two
other judgements after UB, truncation and arbitrary continuation, are `PoolLogic.Logic`'s
(`safe_no_report`). A program the logic proves safe reports no UB under the judgement of any judge
(`PSpec.not_reportsJ`), so neither with the events of a faulting move judged whole, filtered by
`keep`, or, for a move that faults with UB whatever its oracle, filtered by `drop`
(`Judge.ubAlways`, `PSpec.not_reportsJ_ubAlways`), nor with one filter (`Judge.keep`,
`PSpec.not_reportsJ_keep`), nor letter-first (`PSpec.not_reports_letterFirst`), for every model.

The argument is a property of the pool alone (`not_reportsJ_of_reach`): in a run with silenced
threads, the first thread to be silenced is silenced at a fault of kind `ub`, taken from a
configuration reached with no thread silenced yet; such a configuration is reached by `Reach`
(`ReachJ.reach`). So when no fault of kind `ub` is reachable by `Reach`, no thread is ever
silenced, and the fault a report needs does not exist. The logic gives that hypothesis: every
fault reached is a thread error of an allowed kind (`fault_kind`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

section Reach

variable {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}

/-- **Without a reachable fault of kind `ub`, no thread is silenced**: the first thread to be
silenced is silenced at a fault taken from a configuration reached with no thread silenced yet, so
by `Reach`. -/
theorem ReachJ.nil_of_reach
    (hno : ∀ l k i l' f k', Reach p po k₀ l k → MoveFault p po k i l' f k' →
      f.kind p.kind p.poolKinds ≠ .ub)
    {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : ReachJ J p po k₀ L k A) : A = [] := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => exact ih
  | fault hk hr _ he _ ih => subst ih; exact absurd hk (hno _ _ _ _ _ _ hr.reach he)

/-- **A pool with no fault of kind `ub` reachable by `Reach` reports no UB with silenced
threads**, whatever the judge of a faulting move's events, for every model. -/
theorem not_reportsJ_of_reach
    (hno : ∀ l k i l' f k', Reach p po k₀ l k → MoveFault p po k i l' f k' →
      f.kind p.kind p.poolKinds ≠ .ub)
    (J : Judge σ μ ε E C R M) (Mdl : RunModel (Ev E M)) : ¬ ReportsJ J Mdl p po k₀ := by
  rintro ⟨L, i, f, hk, ⟨A, hs, hi⟩, -⟩
  cases hs with
  | reach hr => rw [ReachJ.nil_of_reach hno hr] at hi; cases hi
  | ends hr _ he _ =>
    have hA := ReachJ.nil_of_reach hno hr
    subst hA
    rw [List.mem_singleton] at hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
    exact hno _ _ _ _ _ _ hr.reach he hk

end Reach

/-! ## The logic's safety under the judgements with silenced threads -/

variable {p : Prog σ μ ε E C R M} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **A fault reached from a configuration satisfying the invariant is not of kind `ub`**, under
`kindQE` for the program's classifier: it is a thread error of an allowed kind (`fault_kind`). -/
theorem PSpec.fault_not_ub (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀) :
    ∀ l k i l' f k', Reach p po k₀ l k → MoveFault p po k i l' f k' →
      f.kind p.kind p.poolKinds ≠ .ub := by
  intro l k i l' f k' hr he
  obtain ⟨e, rfl, ha⟩ := fault_kind sp hQE h₀ hr he
  exact ErrKind.ne_ub_of_allowed ha

/-- **A program the logic proves safe reports no UB with silenced threads, for every judge of a
faulting move's events and every model**, under `kindQE` for the program's classifier. -/
theorem PSpec.not_reportsJ (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀) (J : Judge σ μ ε E C R M)
    (Mdl : RunModel (Ev E M)) : ¬ ReportsJ J Mdl p po k₀ :=
  not_reportsJ_of_reach (sp.fault_not_ub hQE h₀) J Mdl

/-- **With the events of a faulting move judged whole, filtered by `keep`, or, for a move that
faults with UB whatever its oracle, filtered by `drop`** (`Judge.ubAlways`): no UB, for every
`keep`, `drop` and model. -/
theorem PSpec.not_reportsJ_ubAlways (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀) (keep drop : Ev E M → Bool)
    (Mdl : RunModel (Ev E M)) : ¬ ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  sp.not_reportsJ hQE h₀ _ Mdl

/-- **With the events judged whole or filtered by `keep`** (`Judge.keep`). -/
theorem PSpec.not_reportsJ_keep (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀) (keep : Ev E M → Bool)
    (Mdl : RunModel (Ev E M)) : ¬ ReportsJ (Judge.keep keep) Mdl p po k₀ :=
  sp.not_reportsJ hQE h₀ _ Mdl

/-- **With the events whole**: letter-first. -/
theorem PSpec.not_reports_letterFirst (sp : PSpec p X K) {tp : SEAssn Blk Loc Cell Info ε σ E}
    (hQE : ∀ i x v c, sp.QE i x v c = kindQE p.kind tp) {po : POrc} {g₀ : K.St}
    {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀) (Mdl : RunModel (Ev E M)) :
    ¬ LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  sp.not_reportsJ hQE h₀ _ Mdl

end FVM.Concurrency
