import FVM.Libraries.Concurrency.Pool.Readings
import FVM.Tests.Concurrency.Pool.LetterFirst

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Readings`

On `wprog` (`FVM.Tests.Concurrency.Pool.LetterFirst`): the main thread's one step sets the memory
to `1`, logged as a memory event, then ends in UB, whatever its oracle. Its events are filtered by
`keepEv` (both filters: the write is dropped as a write and as an access).

* **The readings differ, one way** (`wprog_readingsDiffer`): under `noW`, a model that rejects
  every log with a memory event (a write that makes another thread's read racing), the reading
  that keeps the faulting move's write does not report the UB, the one that drops it does. The
  judge that chooses per move reports (`ReadingsDiffer.toUbAlways`): its claim of no UB fails, and
  the exact verdict makes no claim.
* **The other way** (`wprog_readingsDiffer_mirror`): under `onlyW`, a model that accepts only logs
  with a memory event, the reading that keeps the write reports and the one that drops it does
  not.
* **Every reading reports** (`zprog_reportsEvery`): `zprog`'s step ends in UB and logs nothing, so
  every reading judges its run alike (`reportsEvery_of_reach`), under `noW` too.

`wprog`'s step draws nothing from its oracle, so its runs are the same at every pool oracle
(`w_err_at`, `w_reportsJ_iff`): the verdicts quantify over the oracles.
-/

namespace FVM.Tests.Concurrency.Pool.Readings

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Concurrency.Pool.LetterFirst

/-! ## `wprog` at every oracle -/

/-- **`wprog`'s faulting move, at every oracle**: its step draws nothing. -/
theorem w_err_at (po : POrc) : MoveFault wprog po wk₀ .root wL (.err .ub) wk₁ := rfl

/-- **`wprog`'s move faults with UB whatever its oracle, at every pool oracle.** -/
theorem w_always (po : POrc) : UBAlways wprog po wk₀ .root :=
  fun o => ⟨wL, .err .ub, wk₁, w_err_at (po.setThr .root o), rfl⟩

/-- The only move from `wk₀`, at any oracle, is the faulting one. -/
theorem w_moveFault_at {po : POrc} {i : Tid} {l : List (Ev Nat Nat)} {f : Fault WErr}
    {k : Cfg Nat Nat Nat Unit Nat} (he : MoveFault wprog po wk₀ i l f k) :
    i = .root ∧ l = wL ∧ f = .err .ub ∧ k = wk₁ := by
  obtain ⟨hhas, -⟩ := move_tags he
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
  obtain rfl := w_get (.inl rfl) hth
  have h2 := w_err_at po
  unfold MoveFault at h2 he
  rw [h2] at he
  simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  exact ⟨rfl, h1.symm, h2.symm, h3.symm⟩

theorem w_no_step_at {po : POrc} {i : Tid} {l : List (Ev Nat Nat)} {k : Cfg Nat Nat Nat Unit Nat}
    (h : MoveOk wprog po wk₀ i l k) : False := by
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp h.cases.has
  obtain rfl := w_get (.inl rfl) hth
  have := w_err_at po
  unfold MoveFault at this
  unfold MoveOk at h
  rw [this] at h
  cases h

/-- **The runs of `wprog` with silenced threads, under any judge `J`**: the start, or the fault
with the events `J` judges it by. -/
theorem w_reachJ {J : Judge Nat Nat WErr Nat Unit Nat Nat} {po : POrc} {L : List (Ev Nat Nat)}
    {k : Cfg Nat Nat Nat Unit Nat} {A : List (Tid × Fault WErr)}
    (h : ReachJ J wprog po wk₀ L k A) :
    (L = [] ∧ k = wk₀ ∧ A = []) ∨
      (J wk₀ .root (.err .ub) wL L ∧ k = wk₁ ∧ A = [(.root, .err .ub)]) := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl, rfl⟩
  | @step l l' k k' i A _ hi hs ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact (w_no_step_at hs).elim
    · obtain ⟨th, hth⟩ := Cfg.has_iff.mp hs.cases.has
      obtain rfl := w_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim
  | @fault l l' l'' k k' i f A _ _ hi he hl ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := w_moveFault_at he
      exact .inr ⟨by rw [List.nil_append]; exact hl, rfl, rfl⟩
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := w_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim

/-- **A run of `wprog` with a fault is its faulting move**, judged as `J` says. -/
theorem w_runJ {J : Judge Nat Nat WErr Nat Unit Nat Nat} {po : POrc} {L : List (Ev Nat Nat)}
    {A : List (Tid × Fault WErr)} (h : RunJ J wprog po wk₀ L A) (hA : A ≠ []) :
    J wk₀ .root (.err .ub) wL L := by
  cases h with
  | reach h =>
    rcases w_reachJ h with ⟨-, -, rfl⟩ | ⟨hJ, -, -⟩
    · exact absurd rfl hA
    · exact hJ
  | @ends l l' l'' k k' A' i f h hi he hl =>
    rcases w_reachJ h with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := w_moveFault_at he
      rw [List.nil_append]
      exact hl
    · obtain ⟨hhas, -⟩ := move_tags he
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
      obtain rfl := w_get (.inr rfl) hth
      exact (hi _ (List.mem_singleton_self _)).elim

/-- **A judge reports `wprog`'s UB exactly when the model accepts the log it judges the faulting
move by**, at every oracle. -/
theorem w_reportsJ_iff {J : Judge Nat Nat WErr Nat Unit Nat Nat} {Mdl : RunModel (Ev Nat Nat)}
    {po : POrc} :
    ReportsJ J Mdl wprog po wk₀ ↔ ∃ L, J wk₀ .root (.err .ub) wL L ∧ Mdl (.fin L) := by
  constructor
  · rintro ⟨L, i, f, -, ⟨A, hr, hi⟩, hm⟩
    exact ⟨L, w_runJ hr (List.ne_nil_of_mem hi), hm⟩
  · rintro ⟨L, hJ, hm⟩
    refine ⟨[] ++ L, .root, .err .ub, rfl, ⟨_, .reach (.fault rfl .refl (fun _ h => by cases h)
      (w_err_at po) hJ), List.mem_singleton_self _⟩, ?_⟩
    rwa [List.nil_append]

/-- **Each reading judges `wprog`'s faulting move**: the reading that keeps every event by its
write, every other one by nothing (`keepEv` drops the write; the move is UB whatever its oracle,
so a reading that drops such a move's accesses drops it too). -/
theorem w_reading_iff {r : Reading} {po : POrc} {L : List (Ev Nat Nat)} :
    Judge.reading r keepEv keepEv wprog po wk₀ .root (.err .ub) wL L ↔
      L = if r = .whole then wL else [] := by
  have hU := w_always po
  have hk : (Fault.err WErr.ub).kind wprog.kind wprog.poolKinds = .ub := rfl
  obtain ⟨_ | _, _ | _⟩ := r <;>
    simp [Judge.reading, Judge.unexec, Reading.keepOf, Reading.dropOf, Reading.whole, hU, hk,
      keepEv]

/-- The reading that keeps every event judges it by its write. -/
theorem w_reading_whole {po : POrc} {L : List (Ev Nat Nat)} :
    Judge.reading .whole keepEv keepEv wprog po wk₀ .root (.err .ub) wL L ↔ L = wL := by
  rw [w_reading_iff]
  rfl

/-- Every other reading judges it by nothing. -/
theorem w_reading_ne {r : Reading} (hr : r ≠ .whole) {po : POrc} {L : List (Ev Nat Nat)} :
    Judge.reading r keepEv keepEv wprog po wk₀ .root (.err .ub) wL L ↔ L = [] := by
  rw [w_reading_iff]
  simp [hr]

/-! ## The readings differ -/

/-- **Under `noW` the readings differ on `wprog`**: the reading that drops the faulting move's
writes reports the UB (its judged log is empty), letter-first's, which keeps the write, does not at
any oracle. -/
theorem wprog_readingsDiffer : ReadingsDiffer keepEv keepEv noW wprog wk₀ := by
  refine ⟨⟨⟨false, true⟩, wpo, w_reportsJ_iff.mpr ⟨[], (w_reading_ne (by decide)).mpr rfl,
    fun e he => by cases he⟩⟩, fun h => ?_⟩
  obtain ⟨po, hr⟩ := h .whole
  obtain ⟨L, hJ, hm⟩ := w_reportsJ_iff.mp hr
  rw [w_reading_whole] at hJ
  subst hJ
  exact noW_wL (R := []) hm

/-- **The judge that chooses per move reports it**: its claim of no UB fails, while the exact
verdict is no claim, not UB. -/
example : (∃ po, ReportsJ (Judge.ubAlways keepEv keepEv wprog po) noW wprog po wk₀) ∧
    ¬ ReportsEvery keepEv keepEv noW wprog wk₀ :=
  ⟨wprog_readingsDiffer.toUbAlways, wprog_readingsDiffer.2⟩

/-- The model that accepts only logs with a memory event. -/
def onlyW : RunModel (Ev Nat Nat)
  | .fin L => ∃ e ∈ L, ∃ a, e.2 = .mem a
  | .inf _ => False

/-- **Under `onlyW` the readings differ the other way**: letter-first's reading, which keeps the
write, reports the UB; the reading that drops the faulting move's writes does not at any oracle. -/
theorem wprog_readingsDiffer_mirror : ReadingsDiffer keepEv keepEv onlyW wprog wk₀ := by
  refine ⟨⟨.whole, wpo, w_reportsJ_iff.mpr ⟨wL, w_reading_whole.mpr rfl,
    ⟨_, List.mem_singleton_self _, 1, rfl⟩⟩⟩, fun h => ?_⟩
  obtain ⟨po, hr⟩ := h ⟨false, true⟩
  obtain ⟨L, hJ, hm⟩ := w_reportsJ_iff.mp hr
  rw [w_reading_ne (by decide)] at hJ
  subst hJ
  obtain ⟨e, he, -⟩ := hm
  cases he

/-- **Letter-first and the unexecuted judgement disagree on `wprog`**, both ways round: under `noW`
only the second reports, under `onlyW` only the first. -/
example : (∀ po, ¬ LetterFirst.Reports noW wprog po wk₀) ∧
    ReportsJ (Judge.unexec keepEv keepEv wprog wpo) noW wprog wpo wk₀ ∧
    LetterFirst.Reports onlyW wprog wpo wk₀ ∧
    ∀ po, ¬ ReportsJ (Judge.unexec keepEv keepEv wprog po) onlyW wprog po wk₀ := by
  refine ⟨fun po h => ?_, reportsJ_reading_unexec_iff.mp ((w_reportsJ_iff
    (J := Judge.reading .unexec keepEv keepEv wprog wpo)).mpr ⟨[],
      (w_reading_ne (by decide)).mpr rfl, fun e he => by cases he⟩),
    w_reportsJ_iff.mpr ⟨wL, rfl, ⟨_, List.mem_singleton_self _, 1, rfl⟩⟩, fun po h => ?_⟩
  · obtain ⟨L, rfl, hm⟩ := w_reportsJ_iff.mp h
    exact noW_wL (R := []) hm
  · obtain ⟨L, hJ, hm⟩ := w_reportsJ_iff.mp (reportsJ_reading_unexec_iff.mpr h)
    rw [w_reading_ne (by decide)] at hJ
    subst hJ
    obtain ⟨e, he, -⟩ := hm
    cases he

/-! ## Every reading reports -/

/-- **One step: UB, the memory left as it was**, so the faulting move logs nothing. -/
def zstep (_ : Tid) (_ : Unit) : SemM WErr Nat Nat (Next Nat Nat Unit Nat) :=
  fun _ => ExceptT.mk fun _ => T.ret [] (.error .ub, 0)

/-- The program, `wprog` with `zstep`. -/
def zprog : Prog Nat Nat WErr Nat Unit Nat Nat := { wprog with step := zstep }

/-- `zprog` after its faulting move. -/
def zk₁ : Cfg Nat Nat Nat Unit Nat :=
  match move zprog wpo wk₀ .root with
  | some (.ret _ (_, k)) => k
  | _ => wk₀

/-- **`zprog`'s faulting move logs nothing.** -/
theorem z_err : MoveFault zprog wpo wk₀ .root [] (.err .ub) zk₁ := rfl

/-- **Every reading reports `zprog`'s UB**, under `noW` too: its faulting move logs nothing the
filters could remove (`reportsEvery_of_reach`), so the exact verdict is UB. -/
theorem zprog_reportsEvery : ReportsEvery keepEv keepEv noW zprog wk₀ :=
  reportsEvery_of_reach (.refl _) z_err rfl rfl fun _ he => by simp at he

/-- So the readings do not differ, and letter-first reports, at some oracle. -/
example : ¬ ReadingsDiffer keepEv keepEv noW zprog wk₀ ∧
    ∃ po, LetterFirst.Reports noW zprog po wk₀ :=
  ⟨zprog_reportsEvery.not_differ, zprog_reportsEvery.letterFirst⟩

end FVM.Tests.Concurrency.Pool.Readings
