import FVM.Tests.Memory.Binding.Toy
import FVM.Libraries.Memory.Binding.Chain

/-!
# Tests of `Safe` and `Chain`: the chain on a toy whose links hold

The toy binding to SC (`Toy.TB`, `FVM.Tests.Memory.Binding.Toy`) and a program of one
thread whose first step traps (`trapP`): an end of the run, not UB. The same program over the
graph's modes stands for the sequential program. Every link of the chain is proved, and the chain
concludes the safety judgement (`toy_safe`, `Binding.safe_of_chain`):
* the sequential program reports no UB (`trap_no_reports_ubAlways`): no run with silenced threads moves
  from the start or silences a thread, since its only fault is a trap (`trap_silRunU`);
* its runs realize every SC execution of the judged logs' label functions (`toy_realizes`): the
  only judged log is empty (`toy_safeLogs`), so such an execution has no event, and the empty run
  realizes it in the empty order;
* no consistent run ends `unsupported` (`trap_noFault`): the trap is of an allowed kind;
* race freedom and DRF-SC with the trivial properties, and the simulations with nothing to match
  (`SimUB.of_no_ub`, `SimFault.of_none`);
* no graph error (`Binding.NoGraphErr.of_allowed`): the toy has no race (`RaceRule.none`) and maps
  no flag to an error.

The safety judgement then gives the exact one (`Binding.Safe.exact`): no reading of a faulting
move reports UB, so the readings do not differ either.

The instance is degenerate: the program has no UB, so the simulation and DRF-SC are not exercised.
It shows that the links can hold together and that the chain composes; a program with UB in some
runs needs a simulation by another program's runs.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Safe

open FVM FVM.Memory FVM.Concurrency Graph
open FVM.Tests.Memory.Binding.Toy (TB Mode)

/-! ## A thread that traps -/

/-- **One thread whose first step traps**: an end of the run, not UB. Its events are `M`'s. -/
def trapP (M : Type) : Prog Unit Unit Unit Empty Unit Unit M where
  L := Lens.self Unit
  step _ _ := throw ()
  kind _ := .trap

/-- The start: the one thread, about to step. -/
def trapK : Cfg Unit Unit Empty Unit Unit := Cfg.init () () ()

variable {M : Type}

/-- The thread's move, read off. -/
def trapEnd (M : Type) (po : POrc) : List (Ev Empty M) × Cfg Unit Unit Empty Unit Unit :=
  match move (trapP M) po trapK .root with
  | some (.ret l (_, k')) => (l, k')
  | _ => ([], trapK)

theorem trap_err (po : POrc) :
    MoveFault (trapP M) po trapK .root (trapEnd M po).1 (.err ()) (trapEnd M po).2 := rfl

theorem trapEnd_evs (po : POrc) : (trapEnd M po).1 = [] := rfl

/-- The start's only thread is the main thread. -/
theorem trap_get {i : Tid} {th : Thr Unit Unit Empty Unit Unit} (h : trapK.get i = some th) :
    i = .root := by
  have := Cfg.get_id h
  have hm := Cfg.get_mem h
  simp [trapK, Cfg.init] at hm
  rw [← this, hm]

theorem trap_no_step {po : POrc} {i : Tid} {l : List (Ev Empty M)}
    {k' : Cfg Unit Unit Empty Unit Unit} (h : MoveOk (trapP M) po trapK i l k') : False := by
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp h.cases.has
  obtain rfl := trap_get hth
  have := trap_err (M := M) po
  unfold MoveFault at this
  unfold MoveOk at h
  rw [this] at h
  cases h

theorem trap_err_eq {po : POrc} {i : Tid} {l : List (Ev Empty M)} {f : Fault Unit}
    {k' : Cfg Unit Unit Empty Unit Unit} (h : MoveFault (trapP M) po trapK i l f k') :
    l = [] ∧ f = .err () := by
  obtain ⟨hhas, -⟩ := move_tags h
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp hhas
  obtain rfl := trap_get hth
  have h2 := trap_err (M := M) po
  unfold MoveFault at h2 h
  rw [h2] at h
  simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at h
  obtain ⟨hl, hf, -⟩ := h
  exact ⟨hl ▸ trapEnd_evs po, hf.symm⟩

/-- **No run with silenced threads moves from the start**: the only move is a trap, which does not
silence. -/
theorem trap_reachSU {keep drop : Ev Empty M → Bool} {po : POrc} {L : List (Ev Empty M)}
    {k : Cfg Unit Unit Empty Unit Unit} {A : List (Tid × Fault Unit)}
    (h : ReachJ (Judge.ubAlways keep drop (trapP M) po) (trapP M) po trapK L k A) : L = [] ∧ k = trapK ∧ A = [] := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step _ _ hs ih =>
    obtain ⟨-, rfl, -⟩ := ih
    exact (trap_no_step hs).elim
  | fault hk _ _ he _ ih =>
    obtain ⟨-, rfl, -⟩ := ih
    obtain ⟨-, rfl⟩ := trap_err_eq he
    simp [Fault.kind, trapP] at hk

/-- **A run with silenced threads logs nothing, and ends, if at all, by the trap.** -/
theorem trap_silRunU {keep drop : Ev Empty M → Bool} {po : POrc} {L : List (Ev Empty M)}
    {A : List (Tid × Fault Unit)} (h : RunJ (Judge.ubAlways keep drop (trapP M) po) (trapP M) po trapK L A) :
    L = [] ∧ ∀ x ∈ A, x.2 = .err () := by
  cases h with
  | reach h =>
    obtain ⟨rfl, -, rfl⟩ := trap_reachSU h
    exact ⟨rfl, fun _ h => (nomatch h)⟩
  | ends h _ he hj =>
    obtain ⟨rfl, rfl, rfl⟩ := trap_reachSU h
    obtain ⟨rfl, rfl⟩ := trap_err_eq he
    refine ⟨?_, fun x hx => ?_⟩
    · rcases hj with rfl | rfl | ⟨-, rfl⟩ <;> rfl
    · rcases List.mem_singleton.mp hx with rfl
      rfl

/-- **Every fault of a run with silenced threads is a trap.** -/
theorem trap_kind {keep drop : Ev Empty M → Bool} {po : POrc} {L : List (Ev Empty M)}
    {A : List (Tid × Fault Unit)} (h : RunJ (Judge.ubAlways keep drop (trapP M) po) (trapP M) po trapK L A) :
    ∀ x ∈ A, x.2.kind (trapP M).kind (trapP M).poolKinds = .trap := by
  intro x hx
  rw [(trap_silRunU h).2 x hx]
  rfl

theorem trap_no_ub {keep drop : Ev Empty M → Bool} {po : POrc} {L : List (Ev Empty M)}
    {A : List (Tid × Fault Unit)} (h : RunJ (Judge.ubAlways keep drop (trapP M) po) (trapP M) po trapK L A) :
    ∀ x ∈ A, x.2.kind (trapP M).kind (trapP M).poolKinds ≠ .ub := fun x hx => by
  rw [trap_kind h x hx]
  decide

theorem trap_no_unsupported {keep drop : Ev Empty M → Bool} {po : POrc} {L : List (Ev Empty M)}
    {A : List (Tid × Fault Unit)} (h : RunJ (Judge.ubAlways keep drop (trapP M) po) (trapP M) po trapK L A) :
    ∀ x ∈ A, x.2.kind (trapP M).kind (trapP M).poolKinds ≠ .unsupported := fun x hx => by
  rw [trap_kind h x hx]
  decide

/-- **No consistent run ends `unsupported`**, whatever is filtered and judged. -/
theorem trap_noFault {keep drop : Ev Empty M → Bool} {Mdl : RunModel (Ev Empty M)} :
    NoFault .unsupported keep drop Mdl (trapP M) trapK :=
  fun _ _ _ hr _ => trap_no_unsupported hr

/-- **The program reports no UB**, whatever is filtered and judged. -/
theorem trap_no_reports_ubAlways {keep drop : Ev Empty M → Bool} {Mdl : RunModel (Ev Empty M)}
    {po : POrc} : ¬ ReportsJ (Judge.ubAlways keep drop (trapP M) po) Mdl (trapP M) po trapK :=
  fun ⟨_, _, _, hk, ⟨_, hr, hi⟩, _⟩ => trap_no_ub hr _ hi hk

/-! ## The chain on the toy binding -/

/-- The program over the toy binding's accesses. -/
abbrev toyQ := trapP (Concurrency.Access Nat Nat TB.AMd)

/-- The program over the graph's modes, the sequential program of the chain. -/
abbrev toyP := trapP (Concurrency.Access Nat Nat Mode)

/-- **The only log the judgement judges is the empty one.** -/
theorem toy_safeLogs {L : List (Ev Empty (Concurrency.Access Nat Nat TB.AMd))}
    (h : TB.SafeLogs toyQ trapK L) : L = [] :=
  let ⟨_, _, hr⟩ := h; (trap_silRunU hr).1

/-- **`p`'s runs realize the SC executions of the judged logs' label functions**: such an
execution has no event, and the empty run realizes it in the empty order. -/
theorem toy_realizes :
    ScRealized toyP trapK (fun _ => none) (TB.LogLabs (TB.SafeLogs toyQ trapK)) .forbidden := by
  rintro H ⟨L, hL, hlab⟩ hW -
  obtain rfl := toy_safeLogs hL
  have hnm : ∀ e, ¬ H.mem e := fun e he =>
    TB.graph_nil_mem e (by unfold Graph.mem at he ⊢; rw [hlab]; exact he)
  have hthr : ∀ i (hi : i < H.thr.length), H.thr[i] = [] := by
    intro i hi
    cases hx : H.thr[i] with
    | nil => rfl
    | cons x xs =>
      exact absurd (show H.mem ⟨i, 0⟩ by
        simp [Graph.mem, Graph.lab, List.getElem?_eq_getElem hi, hx]) (hnm _)
  refine ⟨⟨fun _ => ⟨fun _ => 0, fun _ => 0⟩, fun _ => 0⟩, [], ⟨List.nodup_nil,
    fun e => ⟨fun h => (nomatch h), fun h => absurd h (hnm e)⟩,
    fun a _ h => absurd (ord_mem hW h).1 (hnm a)⟩, [], trapK, H.thr.length, .refl _,
    fun _ h => (nomatch h), ?_, ?_⟩
  · exact List.ext_getElem (by simp) fun i h1 _ => by simp [hthr i h1, labsOf]
  · intro a b x y wa wb _ h
    simp at h

/-- **The toy is safe, through the chain**, every link proved. -/
theorem toy_safe : TB.Safe toyQ trapK :=
  Binding.safe_of_chain (p := toyP) (k₀' := trapK) (keep' := fun _ => true) (drop' := fun _ => true)
    (Mdl' := fun _ => True) (obs := fun _ => none) (src := .forbidden) (Free := fun _ => True)
    (RF := fun _ => True) (fun _ => trap_no_reports_ubAlways) trap_noFault toy_realizes
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (SimUB.of_no_ub fun _ _ _ hr _ _ => trap_no_ub hr)
    (SimFault.of_none fun _ _ _ hr _ _ => trap_no_unsupported hr)
    (Binding.NoGraphErr.of_allowed (fun _ _ _ h => nomatch h) fun _ _ h => h.elim)

/-- **What the judgement gives**: no UB under `ReportsJ (Judge.keep notWrite)`, letter-first, nor
with each faulting operation unexecuted (`ReportsJ` at `Judge.unexec`, the language reference's
letter). -/
example (po : POrc) :
    ¬ ReportsJ (Judge.keep Binding.notWrite) TB.wholeModel toyQ po trapK ∧
      ¬ LetterFirst.Reports TB.wholeModel toyQ po trapK ∧
      ¬ ReportsJ (Judge.unexec Binding.notWrite Binding.notAccess toyQ po) TB.wholeModel toyQ po trapK :=
  ⟨toy_safe.not_reportsJ_keep po, toy_safe.not_reports_letterFirst po, toy_safe.no_reportsUnexec po⟩

/-- **And the exact judgement** (`Binding.Safe.exact`): not every reading of the faulting moves
reports UB, and the readings do not differ; no reading reports UB at any oracle. -/
example : TB.SafeExact toyQ trapK ∧
    ∀ r po, ¬ ReportsJ (Judge.reading r Binding.notWrite Binding.notAccess toyQ po) TB.wholeModel
      toyQ po trapK :=
  ⟨toy_safe.exact, (Binding.safeExact_iff.mp toy_safe.exact).1⟩

/-- **The transfer alone** (`no_reports_ubAlways_of_sim`): from the sequential program's freedom from
UB, a simulation and a property of the consistent runs. -/
example : TB.Safe toyQ trapK :=
  Binding.safe_of_sim (p := toyP) (k₀' := trapK) (keep' := fun _ => true) (drop' := fun _ => true)
    (Mdl' := fun _ => True) (RF := fun _ => True) (fun _ => trap_no_reports_ubAlways) trap_noFault
    (SimUB.of_no_ub fun _ _ _ hr _ _ => trap_no_ub hr)
    (SimFault.of_none fun _ _ _ hr _ _ => trap_no_unsupported hr)
    (ConsRF.of_model fun _ _ => trivial)
    (Binding.NoGraphErr.of_allowed (fun _ _ _ h => nomatch h) fun _ _ h => h.elim)

/-- **Every fault of a consistent run of the toy has an allowed kind** (`Binding.Safe.allowed`). -/
example {po : POrc} {L : List (Ev Empty (Concurrency.Access Nat Nat TB.AMd))}
    {A : List (Tid × Fault Unit)}
    (hr : RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess toyQ po) toyQ po trapK L A) (hm : TB.WCons L) :
    ∀ x ∈ A, (x.2.kind toyQ.kind toyQ.poolKinds).allowed = true :=
  toy_safe.allowed hr hm

end FVM.Tests.Memory.Binding.Safe
