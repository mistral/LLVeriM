import FVM.Libraries.Memory.Binding.Whole
import FVM.Libraries.Concurrency.Pool.Readings

/-!
# The safety judgement of a binding, and its transfer from another program

**The safety judgement** (`Binding.Safe b q k₀`): at every oracle, no run of `q` from `k₀` with
silenced threads, consistent as a whole under the binding's model, has a fault of kind `ub`, a
faulting move's writes being optional and the accesses of a move that faults whatever its oracle
optional too (`ReportsJ (Judge.ubAlways notWrite notAccess)`, `FVM.Libraries.Memory.Binding.Whole`);
no such run has a fault of kind `unsupported` (`NoFault`): a run the model does not support is
not safe, so every fault of a consistent run is of an allowed kind (`Safe.allowed`); and no such
run has an error its graph raises of a kind that is not allowed (`Binding.NoGraphErr`): a race the
binding's rule makes an error (`Graph.RaceErr`), or a flag of the model the binding maps to one
(`Binding.flagErr`), of kind `ub` or `unsupported` (`Safe.graphErr_allowed`). Its first part
is the top of the proved lattice of judgements over runs with silenced threads (the instances of
`ReportsJ`), so it gives each of them; arbitrary continuation (`PostUB.Reports .arb`) is not among them:
* `ReportsJ (Judge.keep notWrite)` and letter-first (`Safe.not_reportsJ_keep`,
  `Safe.not_reports_letterFirst`);
* the judgement with each faulting operation unexecuted, the language reference's letter
  (`Safe.no_reportsUnexec`, from `ReportsJ.ubAlways_of_unexec`);
* soundness: every consistent run with silenced threads silences none and is a run of the
  program (`Safe.sound`).

A claim of the judgement can later be weakened to `ReportsJ (Judge.keep notWrite)` without breaking
a proof of it; the converse would.

**The exact judgement** (`Binding.SafeExact`, `FVM.Libraries.Concurrency.Pool.Readings`). The first
part judges each faulting move, an ending fault of another kind included, by its events whole or by
any filter a reading uses (without its writes, or, for a move UB whatever its oracle, without its
accesses): it reports at least what each reading reports, and more through runs that mix the
readings or filter such an ending fault. Exact to a language's definition that leaves the answer
open, a program has UB where every reading reports (`ReportsEvery`) and no claim is made where the
readings differ (`ReadingsDiffer`); `SafeExact` claims neither, no `unsupported` end and no graph
error that is not allowed, these two judged as in `Safe`. The judgement keeps every claim of the
exact one (`Safe.exact`), and is it when no faulting move logs an event the filters remove
(`safe_iff_exact_of_fixed`; docs: bindings, "The exact safety judgement").

**The transfer** (`no_reports_ubAlways_of_sim`, `NoFault.of_sim`, and `Binding.safe_of_sim` at the
judgement, which takes the graph errors as a hypothesis of their own: a rule that makes no race an
error and a binding that maps no flag to one give it, `Binding.NoGraphErr.of_allowed`): a program
`q` has no consistent run with a fault of kind `κ` when another program `p` has none, given
* a simulation of `q`'s runs with such a fault by `p`'s (`SimFault κ`; `SimUB` for `ub`): every run
  of `q` with silenced threads whose log the model accepts and satisfies `RF`, and that has a fault
  of kind `κ`, is matched by a run of `p` with the same property under `p`'s judgement;
* and that every consistent run of `q` satisfies `RF` (`ConsRF`).

In the intended use `q` runs over a memory that guesses its reads, `p` over a sequential memory that
logs its accesses, `RF` is race freedom, and `ConsRF` comes from DRF-SC
(`FVM.Libraries.Memory.Binding.Chain`): the simulation is only asked of race-free runs, in which
every read can read the last write of an order of the run's events.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

/-! ## The transfer between programs -/

section Transfer

variable {σ μ ε E C R M σ' μ' ε' E' C' R' M' : Type}

/-- **A simulation of a program's runs with a fault of kind `κ` by another program's**, on the runs
whose log satisfies `RF`: every run of `q` from `k₀` with silenced threads, its faulting moves'
events judged by `keep` and `drop` (`RunJ` at `Judge.ubAlways`), whose log `Mdl` accepts and
satisfies `RF`, and that has a fault of kind `κ`, is matched, at some oracle, by such a run of `p`
from `k₀'` judged by `keep'`, `drop'` and `Mdl'`. -/
def SimFault (κ : ErrKind) (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M))
    (RF : List (Ev E M) → Prop) (q : Prog σ μ ε E C R M) (k₀ : Cfg σ μ E C R)
    (keep' drop' : Ev E' M' → Bool) (Mdl' : RunModel (Ev E' M')) (p : Prog σ' μ' ε' E' C' R' M')
    (k₀' : Cfg σ' μ' E' C' R') : Prop :=
  ∀ po L A, RunJ (Judge.ubAlways keep drop q po) q po k₀ L A → Mdl (.fin L) → RF L →
    (∃ x ∈ A, x.2.kind q.kind q.poolKinds = κ) →
    ∃ po' L' A', RunJ (Judge.ubAlways keep' drop' p po') p po' k₀' L' A' ∧ Mdl' (.fin L') ∧
      ∃ x ∈ A', x.2.kind p.kind p.poolKinds = κ

/-- **A simulation of a program's runs that report UB by another program's** (`SimFault .ub`): a
silenced thread's fault of kind `ub` is what `ReportsJ` at `Judge.ubAlways` reports. -/
abbrev SimUB (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M)) (RF : List (Ev E M) → Prop)
    (q : Prog σ μ ε E C R M) (k₀ : Cfg σ μ E C R) (keep' drop' : Ev E' M' → Bool)
    (Mdl' : RunModel (Ev E' M')) (p : Prog σ' μ' ε' E' C' R' M') (k₀' : Cfg σ' μ' E' C' R') :
    Prop :=
  SimFault .ub keep drop Mdl RF q k₀ keep' drop' Mdl' p k₀'

/-- **No consistent run has a fault of kind `κ`**: no run of `q` from `k₀` with silenced threads,
its faulting moves' events judged by `keep` and `drop`, whose log `Mdl` accepts, at any oracle. -/
def NoFault (κ : ErrKind) (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M))
    (q : Prog σ μ ε E C R M) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ po L A, RunJ (Judge.ubAlways keep drop q po) q po k₀ L A → Mdl (.fin L) →
    ∀ x ∈ A, x.2.kind q.kind q.poolKinds ≠ κ

/-- **Every consistent run satisfies `RF`**: the log of every run of `q` from `k₀` with silenced
threads, its faulting moves' events judged by `keep` and `drop`, that `Mdl` accepts. -/
def ConsRF (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M)) (q : Prog σ μ ε E C R M)
    (k₀ : Cfg σ μ E C R) (RF : List (Ev E M) → Prop) : Prop :=
  ∀ po L A, RunJ (Judge.ubAlways keep drop q po) q po k₀ L A → Mdl (.fin L) → RF L

variable {keep drop : Ev E M → Bool} {Mdl : RunModel (Ev E M)} {RF : List (Ev E M) → Prop}
  {q : Prog σ μ ε E C R M} {k₀ : Cfg σ μ E C R} {keep' drop' : Ev E' M' → Bool}
  {Mdl' : RunModel (Ev E' M')} {p : Prog σ' μ' ε' E' C' R' M'} {k₀' : Cfg σ' μ' E' C' R'}

/-- **A report of `q` is one of `p`**, under the simulation, when the consistent runs of `q`
satisfy `RF`. -/
theorem SimUB.reports_ubAlways (hsim : SimUB keep drop Mdl RF q k₀ keep' drop' Mdl' p k₀')
    (hrf : ConsRF keep drop Mdl q k₀ RF) {po : POrc} (h : ReportsJ (Judge.ubAlways keep drop q po) Mdl q po k₀) :
    ∃ po', ReportsJ (Judge.ubAlways keep' drop' p po') Mdl' p po' k₀' := by
  obtain ⟨L, i, f, hk, ⟨A, hr, hi⟩, hm⟩ := h
  obtain ⟨po', L', A', hr', hm', ⟨j, g⟩, hj, hg⟩ :=
    hsim po L A hr hm (hrf po L A hr hm) ⟨(i, f), hi, hk⟩
  exact ⟨po', L', j, g, hg, ⟨A', hr', hj⟩, hm'⟩

/-- **The transfer**: `q` reports no UB at any oracle when `p` reports none, given the simulation of
`q`'s consistent runs that satisfy `RF` and report UB by `p`'s (`SimUB`), and that every consistent
run of `q` satisfies `RF` (`ConsRF`). -/
theorem no_reports_ubAlways_of_sim (hseq : ∀ po', ¬ ReportsJ (Judge.ubAlways keep' drop' p po') Mdl' p po' k₀')
    (hsim : SimUB keep drop Mdl RF q k₀ keep' drop' Mdl' p k₀')
    (hrf : ConsRF keep drop Mdl q k₀ RF) (po : POrc) : ¬ ReportsJ (Judge.ubAlways keep drop q po) Mdl q po k₀ :=
  fun h => let ⟨po', h'⟩ := hsim.reports_ubAlways hrf h; hseq po' h'

/-- **No report of UB is no consistent run with a fault of kind `ub`.** -/
theorem noFault_ub_iff : NoFault .ub keep drop Mdl q k₀ ↔ ∀ po, ¬ ReportsJ (Judge.ubAlways keep drop q po) Mdl q po k₀ :=
  ⟨fun h po ⟨L, i, f, hk, ⟨A, hr, hi⟩, hm⟩ => h po L A hr hm (i, f) hi hk,
    fun h po L A hr hm x hx hk => h po ⟨L, x.1, x.2, hk, ⟨A, hr, hx⟩, hm⟩⟩

/-- **The transfer for a kind `κ`**: `q`'s consistent runs have no fault of kind `κ` when `p`'s
have none, given the simulation of `q`'s consistent runs that satisfy `RF` and have such a fault by
`p`'s (`SimFault κ`), and that every consistent run of `q` satisfies `RF` (`ConsRF`). -/
theorem NoFault.of_sim {κ : ErrKind} (hseq : NoFault κ keep' drop' Mdl' p k₀')
    (hsim : SimFault κ keep drop Mdl RF q k₀ keep' drop' Mdl' p k₀')
    (hrf : ConsRF keep drop Mdl q k₀ RF) : NoFault κ keep drop Mdl q k₀ := by
  intro po L A hr hm x hx hk
  obtain ⟨po', L', A', hr', hm', y, hy, hk'⟩ := hsim po L A hr hm (hrf po L A hr hm) ⟨x, hx, hk⟩
  exact hseq po' L' A' hr' hm' y hy hk'

/-- **Without a fault of kind `κ` in `q`'s consistent runs that satisfy `RF`, the simulation holds**
for every `p`: there is nothing to match. -/
theorem SimFault.of_none {κ : ErrKind}
    (h : ∀ po L A, RunJ (Judge.ubAlways keep drop q po) q po k₀ L A → Mdl (.fin L) → RF L →
      ∀ x ∈ A, x.2.kind q.kind q.poolKinds ≠ κ) :
    SimFault κ keep drop Mdl RF q k₀ keep' drop' Mdl' p k₀' :=
  fun po L A hr hm hrf ⟨x, hx, hk⟩ => absurd hk (h po L A hr hm hrf x hx)

/-- **Without UB in `q`'s consistent runs that satisfy `RF`, the simulation holds** for every `p`
(`SimFault.of_none`). -/
theorem SimUB.of_no_ub
    (h : ∀ po L A, RunJ (Judge.ubAlways keep drop q po) q po k₀ L A → Mdl (.fin L) → RF L →
      ∀ x ∈ A, x.2.kind q.kind q.poolKinds ≠ .ub) :
    SimUB keep drop Mdl RF q k₀ keep' drop' Mdl' p k₀' :=
  SimFault.of_none h

/-- **Every property of the logs holds of the consistent runs when the model accepts no log with
it false.** -/
theorem ConsRF.of_model (h : ∀ L, Mdl (.fin L) → RF L) : ConsRF keep drop Mdl q k₀ RF :=
  fun _ L _ _ hm => h L hm

end Transfer

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O) [DecidableEq X]

/-! ## The errors a run's graph raises -/

/-- **An error the graph of the log `L` raises**, of kind `k`: a race the binding's rule makes an
error (`Graph.RaceErr`), or a flag of the model the binding maps to one (`flagErr`). Both are read
on the graph of the whole log. -/
def GraphErr (L : List (Ev E (Access X V b.AMd))) (k : ErrKind) : Prop :=
  (b.graph L).RaceErr b.rule k ∨ b.flagErr (b.graph L) k

/-- **No consistent run raises an error that is not allowed**: every error the graph of a run of
`q` from `k₀` with silenced threads, consistent as a whole, raises is of an allowed kind
(`ErrKind.allowed`: a trap or an exhausted resource), at every oracle. -/
def NoGraphErr {σ μ ε C R : Type} (q : Prog σ μ ε E C R (Access X V b.AMd)) (k₀ : Cfg σ μ E C R) :
    Prop :=
  ∀ po L A, RunJ (Judge.ubAlways notWrite notAccess q po) q po k₀ L A → b.WCons L →
    ∀ k, b.GraphErr L k → k.allowed = true

/-! ## The safety judgement -/

/-- **The safety judgement of a program whose events are the binding's accesses**: at every oracle,
no run of `q` from `k₀` with silenced threads, consistent as a whole under the binding's model
(`wholeModel`), has a fault of kind `ub`, a faulting move's writes being optional and the accesses
of a move that faults with UB whatever its oracle optional too
(`ReportsJ (Judge.ubAlways notWrite notAccess)`); none has a fault of kind `unsupported`
(`NoFault`): a run the model does not support is not safe; and none raises an error on its graph,
a race's or a flag's, of a kind that is not allowed (`NoGraphErr`). -/
def Safe {σ μ ε C R : Type} (q : Prog σ μ ε E C R (Access X V b.AMd)) (k₀ : Cfg σ μ E C R) :
    Prop :=
  (∀ po, ¬ ReportsJ (Judge.ubAlways notWrite notAccess q po) b.wholeModel q po k₀) ∧
    NoFault .unsupported notWrite notAccess b.wholeModel q k₀ ∧ b.NoGraphErr q k₀

variable {b} {σ μ ε C R : Type} {q : Prog σ μ ε E C R (Access X V b.AMd)} {k₀ : Cfg σ μ E C R}

theorem safe_iff : b.Safe q k₀ ↔ (∀ po, ¬ ReportsJ (Judge.ubAlways notWrite notAccess q po) b.wholeModel q po k₀) ∧
    NoFault .unsupported notWrite notAccess b.wholeModel q k₀ ∧ b.NoGraphErr q k₀ :=
  Iff.rfl

/-- **A rule and flags that raise only allowed errors raise none that is not**, on every run. -/
theorem NoGraphErr.of_allowed (hr : ∀ l l' k, b.rule.err l l' = some k → k.allowed = true)
    (hf : ∀ G k, b.flagErr G k → k.allowed = true) : b.NoGraphErr q k₀ :=
  fun _ _ _ _ _ k h => h.elim (fun ⟨_, _, la, lb, _, _, _, he⟩ => hr la lb k he) (hf _ k)

/-- **Every fault of a consistent run has an allowed kind** (`ErrKind.allowed`: `trap` or
`exhausted`): not `ub`, which the judgement reports, nor `unsupported`. -/
theorem Safe.allowed (h : b.Safe q k₀) {po : POrc} {L : List (Ev E (Access X V b.AMd))}
    {A : List (Tid × Fault ε)} (hr : RunJ (Judge.ubAlways notWrite notAccess q po) q po k₀ L A) (hm : b.WCons L) :
    ∀ x ∈ A, (x.2.kind q.kind q.poolKinds).allowed = true := by
  intro x hx
  have hub := (noFault_ub_iff.mpr h.1) po L A hr hm x hx
  have hun := h.2.1 po L A hr hm x hx
  revert hub hun
  cases x.2.kind q.kind q.poolKinds <;> simp [ErrKind.allowed]

/-- **Every error a consistent run's graph raises has an allowed kind**: neither `ub` nor
`unsupported` (`ErrKind.ne_ub_of_allowed`, `ErrKind.ne_unsupported_of_allowed`). -/
theorem Safe.graphErr_allowed (h : b.Safe q k₀) {po : POrc} {L : List (Ev E (Access X V b.AMd))}
    {A : List (Tid × Fault ε)} (hr : RunJ (Judge.ubAlways notWrite notAccess q po) q po k₀ L A)
    (hm : b.WCons L) {k : ErrKind} (he : b.GraphErr L k) : k.allowed = true :=
  h.2.2 po L A hr hm k he

/-- **The judgement gives `ReportsJ (Judge.keep notWrite)`'s** (`reportsJ_ubAlways_sound`). -/
theorem Safe.not_reportsJ_keep (h : b.Safe q k₀) (po : POrc) :
    ¬ ReportsJ (Judge.keep notWrite) b.wholeModel q po k₀ :=
  (reportsJ_ubAlways_sound (h.1 po)).2.1

/-- **And letter-first's** (`reportsJ_ubAlways_sound`). -/
theorem Safe.not_reports_letterFirst (h : b.Safe q k₀) (po : POrc) :
    ¬ LetterFirst.Reports (ε := ε) b.wholeModel q po k₀ :=
  (reportsJ_ubAlways_sound (h.1 po)).2.2

/-- **And the judgement with each faulting operation unexecuted** (`ReportsJ` at `Judge.unexec`, the
language reference's letter): a faulting operation's writes removed, its reads too when it is UB
whatever its oracle (`ReportsJ.ubAlways_of_unexec`). -/
theorem Safe.no_reportsUnexec (h : b.Safe q k₀) (po : POrc) :
    ¬ ReportsJ (Judge.unexec notWrite notAccess q po) b.wholeModel q po k₀ :=
  fun hl => h.1 po hl.ubAlways_of_unexec

/-- **Soundness**: every run with silenced threads consistent as a whole silences none, and is a
run of the program (`reportsJ_ubAlways_sound`). -/
theorem Safe.sound (h : b.Safe q k₀) (po : POrc) {L : List (Ev E (Access X V b.AMd))}
    {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)}
    (hr : ReachJ (Judge.ubAlways notWrite notAccess q po) q po k₀ L k A) (hm : b.WCons L) :
    A = [] ∧ Reach q po k₀ L k :=
  (reportsJ_ubAlways_sound (h.1 po)).1 L k A hr hm

/-- **The exact safety judgement of a program whose events are the binding's accesses**: not every
reading of the faulting moves reports UB (`ReportsEvery`), the readings do not differ
(`ReadingsDiffer`: some reading reports UB and not every one does, which the language's definition
leaves open), no run has a fault of kind `unsupported` (`NoFault`), and no run raises an error on
its graph of a kind that is not allowed (`NoGraphErr`). The readings judge a faulting move's writes
(`notWrite`) and the accesses of a move UB whatever its oracle (`notAccess`), as `Safe` does, but
uniformly: one reading for every move (`FVM.Libraries.Concurrency.Pool.Readings`). The last two
parts are `Safe`'s, over the runs `Judge.ubAlways` judges, among them every reading's. -/
def SafeExact {σ μ ε C R : Type} (q : Prog σ μ ε E C R (Access X V b.AMd)) (k₀ : Cfg σ μ E C R) :
    Prop :=
  ¬ ReportsEvery notWrite notAccess b.wholeModel q k₀ ∧
    ¬ ReadingsDiffer notWrite notAccess b.wholeModel q k₀ ∧
    NoFault .unsupported notWrite notAccess b.wholeModel q k₀ ∧ b.NoGraphErr q k₀

/-- **The exact judgement, unfolded**: no reading reports UB at any oracle, no run ends
`unsupported`, and no run raises a graph error that is not allowed. -/
theorem safeExact_iff : b.SafeExact q k₀ ↔
    (∀ r po, ¬ ReportsJ (Judge.reading r notWrite notAccess q po) b.wholeModel q po k₀) ∧
      NoFault .unsupported notWrite notAccess b.wholeModel q k₀ ∧ b.NoGraphErr q k₀ := by
  rw [noneReports_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- **The judgement keeps every claim of the exact one**: it reports at least what each reading
reports (`not_reportsEvery_of_not_ubAlways`). -/
theorem Safe.exact (h : b.Safe q k₀) : b.SafeExact q k₀ :=
  have ⟨h1, h2⟩ := not_reportsEvery_of_not_ubAlways h.1
  ⟨h1, h2, h.2⟩

/-- **The judgement is the exact one when no faulting move logs an event the filters remove**, at
any oracle (`FaultsFixed`): every reading, and the judgement's first part, is then
letter-first. -/
theorem safe_iff_exact_of_fixed (hfix : ∀ po, FaultsFixed notWrite notAccess q po) :
    b.Safe q k₀ ↔ b.SafeExact q k₀ := by
  rw [safeExact_iff, safe_iff, not_reportsJ_ubAlways_iff_of_fixed hfix]

/-- **The transfer at the judgement** (`no_reports_ubAlways_of_sim`, `NoFault.of_sim`): `q` is safe when a
program `p` reports no UB and has no consistent run with a fault of kind `unsupported` under its
judgement (`keep'`, `drop'`, `Mdl'`), given simulations of `q`'s consistent runs that satisfy `RF`
and have a fault of either kind by `p`'s, that every consistent run of `q` satisfies `RF`, and that
no consistent run of `q` raises an error on its graph that is not allowed (`NoGraphErr`, which no
simulation transfers: `p`'s runs have no graph of `b`'s). -/
theorem safe_of_sim {σ' μ' ε' E' C' R' M' : Type} {p : Prog σ' μ' ε' E' C' R' M'}
    {k₀' : Cfg σ' μ' E' C' R'} {keep' drop' : Ev E' M' → Bool} {Mdl' : RunModel (Ev E' M')}
    {RF : List (Ev E (Access X V b.AMd)) → Prop}
    (hseq : ∀ po', ¬ ReportsJ (Judge.ubAlways keep' drop' p po') Mdl' p po' k₀')
    (hseqU : NoFault .unsupported keep' drop' Mdl' p k₀')
    (hsim : SimUB notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (hsimU : SimFault .unsupported notWrite notAccess b.wholeModel RF q k₀ keep' drop' Mdl' p k₀')
    (hrf : ConsRF notWrite notAccess b.wholeModel q k₀ RF) (herr : b.NoGraphErr q k₀) :
    b.Safe q k₀ :=
  ⟨no_reports_ubAlways_of_sim hseq hsim hrf, NoFault.of_sim hseqU hsimU hrf, herr⟩

end Binding

end FVM.Memory.Binding
