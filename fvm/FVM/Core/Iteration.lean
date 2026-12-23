import FVM.Core.Iteration.Laws
import FVM.Core.Iteration.Bekic
import FVM.Core.Iteration.Fuel
import FVM.Core.Iteration.Combinators

/-!
# Iteration (docs: iteration layer)

The laws of the one loop operator `iter` (`FVM/Core/Iter.lean`):
* `Iteration.Laws` — program equations, all `=`, generic in the monad: cross simulation,
  uniformity and embedding, path compression (`iter_comp`), the codiagonal law, the rolling rule
  and naturality, nested = flat for every grouping (`iter_nest`), lockstep simulation, sequencing;
* `Iteration.Bekic` — `fix` on a product solved one unknown at a time (`bekic`), and transport
  along an isomorphism;
* `Iteration.Fuel` — `iterFuel step k`, the loop run for at most `k` steps, the bottom once out of
  fuel: below `iter`, monotone in `k`, and adequate over `Option`; and `iterN step n`, the state
  after at most `n` steps: the loop is `n` steps, then the loop from there (`iter_eq_iterN`), and
  `iterFuel` is `iterN` with "still running" read as out of fuel (`iterN_stuck_eq_iterFuel`);
* `Iteration.Combinators` — `tryCatch` around a recursive call, for `partial_fixpoint`.

What a bounded check says about the loop is in `FVM.Core.Machine.Bounded`, on every base with a
result view.
-/
