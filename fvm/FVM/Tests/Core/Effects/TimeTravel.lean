import FVM.Core.Effects.TimeTravel
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.TimeTravel`

The outcomes `Out`: `ub` is in the class `isUB`, which `SemM.behAny` reads as any behaviour; `trap`
and `unsupported` are outside it, and ordinary outcomes. A specification that rules out some
behaviour:
* a program that emits an event and then ends with `ub` under some oracle fails it, in the
  any-behaviour reading and in the exception reading alike (`behAny_iff_wp`, `behAny_iff_exc`);
* a program that ends with `trap` instead meets it, in the exception reading by the lift of
  `SemB.forall_noUB_iff_wp` to every oracle (docs: bases, "One theorem on four monads");
* an outcome postcondition that accepts `ub` is unsound under the any-behaviour reading
  (`ub_post_true_unsound`);
* a run that never ends does not reach the class (`ReachesUB` concerns outcomes only), and its
  behaviours in the any-behaviour reading are read by the divergence postcondition.

The last section checks the bridges to the trace layer's monad `SemT` at fixed oracles
(`SemM.reachesUB_iff`, `SemM.behAny_eq`, `SemM.spec_eq`) and the `SemB` theorems of
`FVM.Core.Machine.TimeTravel` and `FVM.Core.Machine.StackLogic` at the trace base, where positions
are histories: reaching the class and reading a `wp` from any history `h`.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.TimeTravel

open FVM

inductive Ev where
  | puts
  deriving DecidableEq, Repr

inductive Out where
  | ub
  | trap
  | unsupported
  deriving DecidableEq, Repr

/-- The class read as any behaviour: `ub` only. `trap` and `unsupported` are ordinary outcomes. -/
abbrev isUB : Out → Prop := (· = .ub)

abbrev M := SemM Out Ticks Ev

/-- The specification: return a positive result, or stop with `trap`; no other outcome (`ub`,
`unsupported`), no divergence. It rules out some behaviour. -/
abbrev spec : T Ev (Except Out Nat × Ticks) → Prop :=
  SemM.spec (fun r _ _ => 0 < r) (fun e _ _ => e = .trap) DivPost.total

theorem spec_nontrivial : ∃ b, ¬ spec b := ⟨.div Str.empty, id⟩

/-! ## The class of outcomes reached after an event -/

/-- Emits `puts`, makes an internal choice, and ends with `ub` when it answers `0`; returns the
answer otherwise. -/
def prog : M Nat := do
  SemM.emit .puts
  let v ← chooseInt
  if v = 0 then throw Out.ub
  pure v

/-- Under the zero oracles the program reaches the class, after emitting `puts`. -/
theorem reaches_ub : SemM.ReachesUB isUB prog Orc.zero {} :=
  ⟨[.puts], .ub, { int := 1 }, rfl, rfl⟩

/-- So, in the any-behaviour reading (under the zero environment oracle), it fails the
specification... -/
example : ¬ ∀ b, SemM.behAny isUB prog Orc.zero.env {} b → spec b :=
  not_behAny_of_reachesUB _ _ _ spec_nontrivial Orc.zero.int reaches_ub

/-- ...and, equivalently, the exception reading fails at some oracle. -/
example : ¬ ∀ o, wp prog (fun a _ => fun _ _ => 0 < a)
    (fun e s' h => ¬ isUB e ∧ (fun e _ _ => e = Out.trap) e s' h, DivPost.total) o {} [] := by
  rw [← SemM.behAny_iff_wp _ _ _ _ _ _ spec_nontrivial]
  exact fun h => not_behAny_of_reachesUB _ _ _ spec_nontrivial Orc.zero.int reaches_ub
    (h Orc.zero.env)

/-- ...and so does the any-behaviour reading against every environment oracle, through the exception
reading (`behAny_iff_exc`): at the zero oracles it reaches the class. -/
example : ¬ ∀ env b, SemM.behAny isUB prog env {} b → spec b := by
  rw [SemM.behAny_iff_exc isUB prog {} spec spec_nontrivial]
  exact fun h => (h Orc.zero).1 reaches_ub

/-! ## An outcome outside the class -/

/-- Emits `puts`, makes an internal choice, and ends with `trap` when it answers `0`; returns the
answer plus one otherwise. -/
def trapping : M Nat := do
  SemM.emit .puts
  let v ← chooseInt
  if v = 0 then throw Out.trap
  pure (v + 1)

/-- The specification with an outcome postcondition that excludes the class, by `vcgen`. -/
theorem trapping_spec : ⦃ fun _ _ _ => True ⦄ trapping
    ⦃ fun a _ _ _ => 0 < a; (((fun e _ _ => ¬ isUB e ∧ e = Out.trap), DivPost.total) :
      SemM.EPost Out Ticks Ev) ⦄ := by
  vcgen [trapping]
  all_goals simp

/-- Its behaviours in the any-behaviour reading meet the specification: `trap` is an ordinary
behaviour. -/
example : ∀ env b, SemM.behAny isUB trapping env {} b → spec b := by
  rw [SemM.behAny_iff_wp _ _ _ _ _ _ spec_nontrivial]
  exact fun o => trapping_spec.le_wp o {} [] trivial

/-- **The lift of the exception reading**: `SemB.forall_noUB_iff_wp` at every oracle, through
`SemM.reachesUB_iff`. At every oracle `trapping` does not reach the class, and meets the
specification. -/
example : ∀ o, ¬ SemM.ReachesUB isUB trapping o {} ∧
    wp trapping (fun a _ _ _ => 0 < a) ((fun e _ _ => e = Out.trap), DivPost.total) o {} [] :=
  fun o => by
    rw [SemM.reachesUB_iff]
    exact (SemB.forall_noUB_iff_wp isUB (ReaderT.run trapping o) {} [] (fun a _ _ => 0 < a)
      (fun e _ _ => e = Out.trap) _ DivPost.total fun _ _ _ => Iff.rfl).mpr
      (trapping_spec.le_wp o {} [] trivial)

/-- An `unsupported` outcome is outside the class too. -/
example : ¬ SemM.ReachesUB isUB (throw Out.unsupported : M Nat) Orc.zero {} := by
  rintro ⟨_, _, _, h, hub⟩; cases h; cases hub

/-- An outcome postcondition that accepts `ub` is unsound under the any-behaviour reading. -/
example : (∀ o, wp (throw Out.ub : M Nat) (fun _ _ _ _ => False)
      (fun _ _ _ => True, DivPost.total) o {} []) ∧
    ¬ ∀ env b, SemM.behAny isUB (throw Out.ub : M Nat) env {} b → spec b :=
  SemM.ub_post_true_unsound isUB .ub rfl {} _ _ spec spec_nontrivial

/-! ## Divergence is not `ReachesUB` -/

/-- Emits `puts`, then never ends. -/
def spinAfterPuts : M Nat := do SemM.emit .puts; SemM.bot

theorem spinAfterPuts_run (o : Orc) : spinAfterPuts.run o {} = .div (Str.ofList [.puts]) := rfl

theorem spinAfterPuts_noUB (o : Orc) : ¬ SemM.ReachesUB isUB spinAfterPuts o {} := by
  rintro ⟨_, _, _, h, _⟩; rw [spinAfterPuts_run] at h; cases h

/-- It never reaches the class, so its behaviours in the any-behaviour reading are its runs: the
specification, which excludes divergence, rejects them... -/
example : ¬ ∀ env b, SemM.behAny isUB spinAfterPuts env {} b → spec b := fun h =>
  h Orc.zero.env _ (.inr ⟨Orc.zero.int, spinAfterPuts_noUB _, rfl⟩)

/-- ...while the partial-correctness specification accepts them. -/
example : ∀ env b, SemM.behAny isUB spinAfterPuts env {} b →
    SemM.spec (fun r _ _ => 0 < r) (fun e _ _ => e = Out.trap) DivPost.partial b := by
  rintro env b (⟨int, hub⟩ | ⟨int, _, rfl⟩)
  · exact absurd hub (spinAfterPuts_noUB _)
  · show SemM.spec _ _ _ (spinAfterPuts.run _ {})
    rw [spinAfterPuts_run]; trivial

/-! ## The `SemB` forms at the trace base -/

/-- At one value of the oracles `prog` is a `SemT` program, and reaching the class there is
`SemM.ReachesUB`. -/
example : SemB.ReachesUB isUB (ReaderT.run prog Orc.zero) {} [] :=
  (SemM.reachesUB_iff isUB prog Orc.zero {}).mp reaches_ub

/-- From any history `h`: the view extends `h` by the run's trace. -/
example (h : List Ev) : SemB.ReachesUB isUB (ReaderT.run prog Orc.zero) {} h :=
  ⟨.ub, { int := 1 }, h ++ [.puts], rfl, rfl⟩

/-- From history `h`, the `wp` reads the outcome `ub` at `h ++ [puts]`. -/
example (h : List Ev) (post : Nat → Ticks → List Ev → Prop) (EU : Out → Ticks → List Ev → Prop)
    (D : DivPost Ev) :
    wp (ReaderT.run prog Orc.zero) post (EU, D) {} h ↔ EU .ub { int := 1 } (h ++ [.puts]) :=
  SemB.holds_wp_of_view_some (B := T Ev) (r := .error .ub) (s' := { int := 1 })
    (j := h ++ [.puts]) _ post EU D rfl

example (env : Oracle) : SemM.behAny isUB prog env {} =
    SemB.behAny isUB (fun int => ReaderT.run prog ⟨int, env⟩) {} [] :=
  SemM.behAny_eq _ _ _ _

example : spec = SemB.spec (B := T Ev) (fun (r : Nat) _ _ => 0 < r) (fun e _ _ => e = Out.trap)
    DivPost.total [] :=
  SemM.spec_eq _ _ _

/-- `SemB.behAny_iff_wp` at the trace base, over the internal oracles with the zero environment
oracle. -/
example : ¬ ∀ int, wp (ReaderT.run prog ⟨int, Orc.zero.env⟩) (fun a _ _ => 0 < a)
    (fun e _ _ => ¬ isUB e ∧ e = Out.trap, DivPost.total) {} [] := fun h =>
  not_behAny_of_reachesUB _ _ _ spec_nontrivial Orc.zero.int
    ((SemM.reachesUB_iff isUB prog Orc.zero {}).mp reaches_ub)
    ((SemB.behAny_iff_wp (B := T Ev) isUB (fun int => ReaderT.run prog ⟨int, Orc.zero.env⟩) {} []
      (fun a _ _ => 0 < a) (fun e _ _ => e = Out.trap) (fun e _ _ => ¬ isUB e ∧ e = Out.trap)
      DivPost.total (fun _ _ _ => Iff.rfl) spec_nontrivial).mpr h)

end FVM.Tests.Core.Effects.TimeTravel
