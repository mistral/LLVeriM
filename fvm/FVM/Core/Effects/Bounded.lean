import FVM.Core.IterMorph
import FVM.Core.Iteration.Fuel
import FVM.Core.Machine.View
import FVM.Core.Machine.Stack
import FVM.Core.Machine.Bounded
import FVM.Core.Trace.Fuel
import FVM.Core.Trace.View
import FVM.Core.Trace.Stack
import FVM.Core.Effects.Monad

/-!
# Bounded verification at `SemM`: the rules that the tactics use

What a check of `iterFuel step k` says about the loop `iter step` needs neither the oracles nor the
trace: the theorems are stated once, on `SemB` over every base with a result view, in
`FVM.Core.Machine.Bounded` (`SemB.bounded_bug_real`, `SemB.bounded_sound`,
`SemB.iter_of_iterFuel_total` and the rest; docs: machine layer, "Bounded checks"). Each holds on
`SemM` at every oracle in a few lines: fix the oracles (`SemM.run_eq_semB`, `ReaderT.run_iter`,
`ReaderT.run_iterFuel`, `ReaderT.triple_run_iff`), read an ended `T` run from the empty history
(`T.view_nil_eq_some`), and apply the `SemB` theorem (docs: bases, "One theorem on four monads").

What a tactic needs on `SemM` itself is stated here: the run of `stuck`, which an unrolling
continues with where its fuel runs out, for `simp` (`SemM.run_stuck`), and its triple for `vcgen`
(`SemM.stuck_spec`), so that `vcgen` proves a total-correctness triple of an unrolling over `SemM`:
the unwinding assertion, from every state that meets the precondition every run leaves within `k`
steps.
-/

open Lean.Order Std.WP

namespace FVM

namespace SemM

variable {ε σ E : Type}

/-- `SemB.run_stuck` at the trace base, where `stuck` is the empty silent divergence. -/
@[simp] theorem run_stuck {α : Type} (o : Orc) (st : σ) :
    (stuck : SemM ε σ E α).run o st = .div Str.empty :=
  SemB.run_stuck (B := T E) st

/-- Provisional. Out of fuel: the precondition is the divergence postcondition of the empty stream
after the history. Under partial correctness the runs beyond the bound are unconstrained, which is
what a bounded check means; under total correctness the precondition is `False`, so `vcgen` must
show the bound is never reached. Registered for `vcgen`; `SemT.stuck_spec` at every oracle. -/
@[spec] theorem stuck_spec {α : Type} (post : α → Assn σ E) (EU : ε → σ → List E → Prop)
    (D : DivPost E) :
    Triple (stuck : SemM ε σ E α) (fun _ _ h => D (Str.prepend h Str.empty)) post (EU, D) :=
  (_root_.ReaderT.triple_run_iff _ _ _ _).mpr fun o => SemT.stuck_spec (fun a => post a o) EU D

end SemM

end FVM
