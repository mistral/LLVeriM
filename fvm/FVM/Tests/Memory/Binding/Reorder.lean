import FVM.Libraries.Memory.Binding.Reorder
import FVM.Tests.Memory.Binding.Pool

/-!
# Tests of `FVM.Libraries.Memory.Binding.Reorder`: the toy binding's runs with a bad join,
re-ordered

The toy binding (`toy`, `FVM.Tests.Memory.Binding.Toy`) has a trivial guessing state and logs one
access per operation, so its programs' runs with a `ub` fault are closed under common-thread
re-orderings (`Binding.reinterleaveClosed`); so are those of `BX`, whose errors include an exit. On
`badJ` (`FVM.Tests.Memory.Binding.Pool`: the main thread spawns a thread that writes `x := 2`, then
joins thread `[5]`, which does not exist), the run that ends in the bad join after the child's write
(`logB`) is re-ordered with the bad join first: the child's write after the main thread's UB is a
run of arbitrary continuation (`logB'`). Truncation and arbitrary continuation report the bad join
on the in-order judgement, a model prefix-reachable by common-thread re-orderings
(`Binding.rules_coincide_sameCommon`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Reorder

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Memory.Binding
open FVM.Tests.Memory.Binding.Toy FVM.Tests.Memory.Binding.ToyLang

theorem hμ : ∀ m m' : B.μ, m = m' := fun _ _ => rfl

theorem hacc : ∀ {β : Type} (o : B.Op β) m v m', (B.acc o m v m').length ≤ 1 := by
  intro β o m v m'
  cases o <;> simp [B, toy, binding, base, gacc]

/-- `logB` with the bad join before the child's write. -/
def logB' : Lg := [([], .spawn [0]), ([], .badJoin [5] .absent), ([0], .mem (.write 0 2 (.plain, some 1)))]

/-- **The child's write after the main thread's bad join is a run of arbitrary continuation with a
`ub` fault.** -/
theorem faultRun_logB' :
    ∃ i f, f.kind BP.kind BP.poolKinds = .ub ∧
      PostUB.FaultRun (ε := Empty) .arb BP poB (B.initCfg .m0) logB' i f := by
  obtain ⟨f, hf⟩ := faultRun_logB
  exact Binding.reinterleaveClosed hμ hacc (fun _ => rfl) badJ pick poB .m0 logB logB' .root f
    (kind_ub_of_stop (fun _ => rfl) hf) (stop_arb hf)
    (SameCommon.of_threads (by decide))

/-- The in-order judgement is prefix-reachable by common-thread re-orderings (by the identity). -/
theorem runModel_sameCommon : PrefixReachableBy SameCommon fun L => B.runModel (.fin L) :=
  PrefixReachableBy.mono (fun L _ h => h ▸ SameCommon.refl L) B.runModel_prefixReachable

/-- **Arbitrary continuation reports the bad join**, from truncation's report, through the
closure under common-thread re-orderings. -/
example : PostUB.Reports (ε := Empty) .arb B.runModel BP poB (B.initCfg .m0) :=
  (Binding.rules_coincide_sameCommon hμ hacc (fun _ => rfl) badJ pick poB .m0
    runModel_sameCommon).mp
    reports_stop

/-- **A binding whose errors include an exit**: `BX`'s write of `99` ends the run (`trap`), and its
programs' runs with a `ub` fault are closed under common-thread re-orderings all the same, the exit,
which logs nothing, ending them last. -/
example : ReinterleaveClosed (ε := Bool) SameCommon (BX.prog exitW pick) poX (BX.initCfg .m0) :=
  Binding.reinterleaveClosed (b := BX) (fun _ _ => rfl) (by intro β o m v m'; cases o <;> simp [BX, gacc])
    (fun _ => rfl) exitW pick poX .m0

/-- **With no keys, a keyed re-ordering is a whole-move re-ordering**: the toy binding's moves,
re-ordered keeping each thread's order, keep each thread's and each key's order over the empty key
type, and back. -/
example (ms ms' : List (Tid × Lg)) (h : SameBlocks ms ms') :
    SameProj (keyTouch (K := Empty) (fun _ κ => κ.elim) (fun _ κ => κ.elim)) ms ms' :=
  sameBlocks_iff_keyTouch_empty.mp h

end FVM.Tests.Memory.Binding.Reorder
