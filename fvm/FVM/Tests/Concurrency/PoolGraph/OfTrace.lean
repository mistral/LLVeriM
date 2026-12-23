import FVM.Libraries.Concurrency.PoolGraph.OfTrace

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.OfTrace`

* a halting run, a silent divergence and a divergence known everywhere, as runs;
* a run is the run of its stream;
* a safety model (a per-event check) accepts the run of an infinite stream because it accepts
  each of its known prefixes (`IsSafety.ofStr_iff`).
-/

namespace FVM.Tests.Concurrency.PoolGraph.OfTrace

open FVM FVM.Concurrency

example : Run.ofT (T.ret [1, 2] () : T Nat Unit) = .fin [1, 2] := Run.ofT_ret _ _

example : Run.ofT (T.div (Str.ofList [3]) : T Nat Unit) = .fin [3] := Run.ofT_div_ofList _

/-- The stream `1, 2, 3, …`, known everywhere. -/
def nats : Str Nat := fun n => some (n + 1)

example : Run.ofT (T.div nats : T Nat Unit) = .inf fun n => n + 1 :=
  Run.ofT_div_total (s := nats) fun _ => rfl

example (ρ : Run Nat) : Run.ofStr ρ.toStr = ρ := Run.ofStr_toStr ρ

/-- The model "no event is `0`", checked event by event: a safety property. -/
def noZero : RunModel Nat := Causal fun _ e => e ≠ 0

theorem noZero_safety : IsSafety noZero := pastDetermined_iff.mp ⟨_, fun _ => Iff.rfl⟩

/-- **The infinite run `1, 2, 3, …` is accepted**, being so on every known prefix. -/
example : noZero (Run.ofStr nats) := by
  refine (noZero_safety.ofStr_iff nats).mpr fun n L hL i hi => ?_
  have := Str.take?_get hL i (by rw [← Str.take?_length hL]; exact hi)
  rw [List.getElem?_eq_getElem hi] at this
  simp only [nats, Option.some.injEq] at this
  rw [this]; omega

end FVM.Tests.Concurrency.PoolGraph.OfTrace
