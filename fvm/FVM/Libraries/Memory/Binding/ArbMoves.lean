import FVM.Libraries.Concurrency.Pool.LetterFirst

/-!
# Arbitrary continuation with no arbitrary move

The runs of arbitrary continuation (`FVM.Libraries.Concurrency.Pool.PostUB`) that make no move after
a fault, each faulting thread's moves ending with its fault, counted by their arbitrary moves
(`ReachArbN`, `ArbRunN`). They are the runs with silenced threads
(`FVM.Libraries.Concurrency.Pool.LetterFirst`, `letterFirst_run_iff`), so arbitrary continuation with no
arbitrary move (`NoArbMoveUB`) is letter-first, `LetterFirst.Reports` (`noArbMoveUB_iff`, a
re-encoding); what arbitrary continuation reports beyond letter-first needs, in every run that
witnesses it, an arbitrary move after a fault (`arb_extra_needs_move`). The count is of moves, not
events: an arbitrary move may emit nothing and still change the configuration (a thread that ends
lets its joiner through).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-- **Reachability under arbitrary continuation, counting the arbitrary moves** (`n`):
`PostUB.Reach .arb` (`PostUB.Reach.toArbN`, `ReachArbN.toPostUB`), each move of a thread that has faulted
counted. -/
inductive ReachArbN (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    List (Ev E M) → Cfg σ μ E C R → List (Tid × Fault ε) → Nat → Prop where
  /-- the start, with no events, no fault and no arbitrary move -/
  | refl : ReachArbN p po k₀ [] k₀ [] 0
  /-- a move without a fault of a thread that has not faulted -/
  | step {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {A : List (Tid × Fault ε)}
      {n : Nat} :
      ReachArbN p po k₀ l k A n → (∀ f, (i, f) ∉ A) → MoveOk p po k i l' k' →
      ReachArbN p po k₀ (l ++ l') k' A n
  /-- a thread that has not faulted takes a fault of kind `ub`, which is recorded -/
  | fault {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
      {A : List (Tid × Fault ε)} {n : Nat} :
      f.kind p.kind p.poolKinds = .ub → ReachArbN p po k₀ l k A n → (∀ f, (i, f) ∉ A) →
      MoveFault p po k i l' f k' → ReachArbN p po k₀ (l ++ l') k' ((i, f) :: A) n
  /-- a thread that has faulted moves arbitrarily, and the move is counted -/
  | arb {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
      {A : List (Tid × Fault ε)} {n : Nat} :
      ReachArbN p po k₀ l k A n → (i, f) ∈ A → ArbStep p po k i l' k' →
      ReachArbN p po k₀ (l ++ l') k' A (n + 1)

theorem ReachArbN.toPostUB {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} {n : Nat} (h : ReachArbN p po k₀ L k A n) :
    PostUB.Reach .arb p po k₀ L k A := by
  induction h with
  | refl => exact .refl
  | step _ hi hs ih => exact .step ih hi hs
  | fault hk _ hi he ih => exact .fault rfl hk ih hi he
  | arb _ hi ha ih => exact .arb ih hi ha

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

theorem PostUB.Reach.toArbN {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach .arb p po k₀ L k A) :
    ∃ n, ReachArbN p po k₀ L k A n := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | step _ hi hs ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .step h hi hs⟩
  | fault _ hk _ hi he ih => obtain ⟨n, h⟩ := ih; exact ⟨n, .fault hk h hi he⟩
  | arb _ hi ha ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .arb h hi ha⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-- **With no arbitrary move, a run of arbitrary continuation is a run with silenced threads.** -/
theorem ReachArbN.toLetterFirst {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} {n : Nat} (h : ReachArbN p po k₀ L k A n) :
    n = 0 → LetterFirst.Reach p po k₀ L k A := by
  induction h with
  | refl => intro; exact .refl
  | step _ hi hs ih => intro hn; exact .step (ih hn) hi hs
  | fault hk _ hi he ih => intro hn; exact .fault hk (ih hn) hi he rfl
  | arb _ _ _ _ => intro hn; cases hn

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding
open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

theorem LetterFirst.Reach.toArbN {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : LetterFirst.Reach p po k₀ L k A) :
    ReachArbN p po k₀ L k A 0 := by
  induction h with
  | refl => exact .refl
  | step _ hi hs ih => exact .step ih hi hs
  | fault hk _ hi he hl ih => subst hl; exact .fault hk ih hi he

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency
open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-- **A run of arbitrary continuation with its faults and its count of arbitrary moves**: as
`ArbRun`, over `ReachArbN`. -/
inductive ArbRunN (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    List (Ev E M) → List (Tid × Fault ε) → Nat → Prop where
  /-- a run of `ReachArbN`, with the faults it took -/
  | reach {L : List (Ev E M)} {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {n : Nat} :
      ReachArbN p po k₀ L k A n → ArbRunN p po k₀ L A n
  /-- a run of `ReachArbN` ended by the fault `f` of a thread `i` that has not faulted -/
  | ends {l l' : List (Ev E M)} {k k' : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid}
      {f : Fault ε} {n : Nat} :
      ReachArbN p po k₀ l k A n → (∀ g, (i, g) ∉ A) → MoveFault p po k i l' f k' →
      ArbRunN p po k₀ (l ++ l') ((i, f) :: A) n

/-- **The runs of arbitrary continuation are the counted ones.** -/
theorem arbRun_iff {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} :
    ArbRun p po k₀ L A ↔ ∃ n, ArbRunN p po k₀ L A n := by
  constructor
  · rintro (h | ⟨h, hi, he⟩)
    · obtain ⟨n, h⟩ := h.toArbN; exact ⟨n, .reach h⟩
    · obtain ⟨n, h⟩ := h.toArbN; exact ⟨n, .ends h hi he⟩
  · rintro ⟨n, h | ⟨h, hi, he⟩⟩
    · exact .reach h.toPostUB
    · exact .ends h.toPostUB hi he

/-- **The runs with silenced threads are the runs of arbitrary continuation with no arbitrary
move.** -/
theorem letterFirst_run_iff {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} :
    LetterFirst.Run p po k₀ L A ↔ ArbRunN p po k₀ L A 0 := by
  constructor
  · rintro (h | ⟨h, hi, he, rfl⟩)
    · exact .reach (LetterFirst.Reach.toArbN h)
    · exact .ends (LetterFirst.Reach.toArbN h) hi he
  · rintro (h | ⟨h, hi, he⟩)
    · exact .reach (h.toLetterFirst rfl)
    · exact .ends (h.toLetterFirst rfl) hi he rfl

/-- **Arbitrary continuation with no arbitrary move reports UB**: some run of arbitrary
continuation in which a thread that faults with UB makes no move after its fault, the others go on,
possibly to another thread's fault of another kind, has a fault of kind `ub`, and the model accepts
its whole log, the faulting moves' own events included. -/
def NoArbMoveUB (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M) (po : POrc)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ∃ L i f A, f.kind p.kind p.poolKinds = .ub ∧ ArbRunN p po k₀ L A 0 ∧ (i, f) ∈ A ∧ Mdl (.fin L)

/-- **Letter-first is arbitrary continuation with no arbitrary move** (`letterFirst_run_iff`): a
re-encoding, not a comparison with a language's reference. Both keep each faulting move's own
events, which the unexecuted judgement removes (`ReportsJ` at `Judge.unexec`). -/
theorem noArbMoveUB_iff {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} : NoArbMoveUB (ε := ε) Mdl p po k₀ ↔ LetterFirst.Reports (ε := ε) Mdl p po k₀ := by
  constructor
  · rintro ⟨L, i, f, A, hk, hr, hi, hm⟩
    exact ⟨L, i, f, hk, ⟨A, letterFirst_run_iff.mpr hr, hi⟩, hm⟩
  · rintro ⟨L, i, f, hk, ⟨A, hr, hi⟩, hm⟩
    exact ⟨L, i, f, A, hk, letterFirst_run_iff.mp hr, hi, hm⟩

/-- **Arbitrary continuation reports UB iff some run, with some count of arbitrary moves, does.** -/
theorem reports_arb_iff {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} :
    PostUB.Reports (ε := ε) .arb Mdl p po k₀ ↔
      ∃ L i f A n, f.kind p.kind p.poolKinds = .ub ∧ ArbRunN p po k₀ L A n ∧ (i, f) ∈ A ∧
        Mdl (.fin L) := by
  constructor
  · rintro ⟨L, i, f, hk, ⟨A, hr, hi⟩, hm⟩
    obtain ⟨n, hn⟩ := arbRun_iff.mp hr
    exact ⟨L, i, f, A, n, hk, hn, hi, hm⟩
  · rintro ⟨L, i, f, A, n, hk, hr, hi, hm⟩
    exact ⟨L, i, f, hk, ⟨A, arbRun_iff.mpr ⟨n, hr⟩, hi⟩, hm⟩

/-- **What arbitrary continuation reports beyond letter-first needs an arbitrary move**: when
letter-first reports nothing, every consistent run of arbitrary continuation with a fault of kind
`ub` makes at least one move of a thread after its fault. -/
theorem arb_extra_needs_move {Mdl : RunModel (Ev E M)} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} (hno : ¬ LetterFirst.Reports (ε := ε) Mdl p po k₀) {L : List (Ev E M)} {i : Tid}
    {f : Fault ε} {A : List (Tid × Fault ε)} {n : Nat} (hk : f.kind p.kind p.poolKinds = .ub)
    (hr : ArbRunN p po k₀ L A n) (hi : (i, f) ∈ A) (hm : Mdl (.fin L)) : 0 < n :=
  Nat.pos_of_ne_zero fun hn => hno (noArbMoveUB_iff.mp ⟨L, i, f, A, hk, hn ▸ hr, hi, hm⟩)

end FVM.Memory.Binding
