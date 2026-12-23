import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.LogicAfterUB

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.LogicAfterUB`

The hand-over of `FVM.Tests.Concurrency.PoolLogic.Logic` (`HandOver`), whose error assertions
are `kindQE` for the program's classifier, reports no UB under the judgements with silenced
threads, for any model: with the events of a faulting move judged whole, filtered, or filtered by
another predicate when it faults whatever its oracle (`not_reportsJ_ubAlways`), with them whole or
filtered (`not_reportsJ_keep`), and whole, letter-first (`not_reports_letterFirst`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.LogicAfterUB

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.PoolLogic.Logic.HandOver (prog spec k₀ start_inv)

/-- **No UB is reported, for every judgement of a faulting move's events and every model.** -/
theorem not_reportsJ_ubAlways (po : POrc) (keep drop : Ev Nat Unit → Bool)
    (Mdl : RunModel (Ev Nat Unit)) : ¬ ReportsJ (Judge.ubAlways keep drop prog po) Mdl prog po k₀ :=
  spec.not_reportsJ_ubAlways (fun _ _ _ _ => rfl) (start_inv po) keep drop Mdl

/-- With the events judged whole or filtered by `keep`. -/
theorem not_reportsJ_keep (po : POrc) (keep : Ev Nat Unit → Bool) (Mdl : RunModel (Ev Nat Unit)) :
    ¬ ReportsJ (Judge.keep keep) Mdl prog po k₀ :=
  spec.not_reportsJ_keep (fun _ _ _ _ => rfl) (start_inv po) keep Mdl

/-- With the events whole: letter-first. -/
theorem not_reports_letterFirst (po : POrc) (Mdl : RunModel (Ev Nat Unit)) :
    ¬ LetterFirst.Reports (ε := TErr) Mdl prog po k₀ :=
  spec.not_reports_letterFirst (fun _ _ _ _ => rfl) (start_inv po) Mdl

end FVM.Tests.Concurrency.PoolLogic.LogicAfterUB
