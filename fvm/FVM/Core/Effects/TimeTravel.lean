import FVM.Core.Machine.TimeTravel
import FVM.Core.Trace.View
import FVM.Core.Effects.Monad

/-!
# A class of outcomes as exceptions or as any behaviour, on the semantic monad

The two readings of a class of outcomes, picked by a predicate `isUB`, and why they agree on safety,
are stated in `FVM.Core.Machine.TimeTravel`, generically (`BehAny`, `behAny_iff_exc`,
`not_behAny_of_reachesUB`) and on the monad `SemB` over every base with a result view
(`SemB.ReachesUB`, `SemB.behAny`, `SemB.behAny_iff_exc`, `SemB.behAny_iff_wp`). This module
instantiates them on `SemM`, at the trace base from the empty history (docs: effects layer, "Time
travel at every environment oracle").

On `SemM` the behaviours under the any-behaviour reading are **indexed by the environment oracle**
(`SemM.behAny`): an outcome of the class, under one resolution of the internal choices, makes every
behaviour possible, while the environment answers stay fixed: they are an input that the program
does not choose. So `SemM.behAny` takes the environment oracle as a parameter and ranges over the
internal one, which needs `Orc`'s two oracles; it is `SemB.behAny` over the family of runs at the
internal oracles, with the environment oracle fixed (`SemM.behAny_eq`).

Unlike the triples of this layer, which hold at every oracle, the any-behaviour reading quantifies
the internal oracle existentially: one resolution that reaches the class is enough. Quantified over
every environment oracle, it agrees with the exception reading at every oracle, for every
specification that rules out a behaviour (`SemM.behAny_iff_exc`). When that specification is a `wp`
that reads no oracle (`SemM.spec`), the exception side is the `wp` at every oracle with `¬ isUB e`
added to the outcome postcondition (`SemM.behAny_iff_wp`; docs: machine layer, "Time travel").

Bridges: `SemM.reachesUB_iff` (reaching the class at fixed oracles is reaching it on the trace
layer's monad at those oracles, from the empty history) and `SemM.behAny_eq`; `SemM.spec` is
`SemB.spec` from the empty history (`SemM.spec_eq`). Every `SemM` theorem here is the `SemB` theorem
through them. A theorem of `FVM.Core.Machine.TimeTravel` on `SemB`, which has no oracles, such as
the exception reading as a `wp` (`SemB.forall_noUB_iff_wp`), holds on `SemM` once both oracles are
fixed, through `SemM.reachesUB_iff`, and is not stated again here (docs: bases, "One theorem on four
monads").

**Scope of `ReachesUB`:** it detects the class raised as an outcome. A silent divergence that a
language forbids is not an outcome but a `div` run with a finite trace. It is ruled out by the
divergence postcondition `DivPost.eventful` for the whole run (docs: trace layer, "The measure rule
for silent steps") or by the per-activation rule (docs: trace layer, "The per-activation rule"),
not by `ReachesUB`.
-/

open Std.WP Lean.Order

namespace FVM

namespace SemM

variable {ε σ E α : Type}

/-- The run at the oracles `o` from state `s` ends with an outcome satisfying `isUB`. Arguments in
the order of `x.run o s`. A run that never ends never reaches the class: excluding a divergence is
the job of a divergence postcondition (docs: machine layer, "Time travel"). -/
def ReachesUB (isUB : ε → Prop) (x : SemM ε σ E α) (o : Orc) (s : σ) : Prop :=
  ∃ l e s', x.run o s = .ret l (.error e, s') ∧ isUB e

/-- **Reaching the class at fixed oracles** is reaching it on the trace layer's monad at those
oracles, from the empty history (the view of `T` reads the trace off, `T.view_nil_eq_some`). -/
theorem reachesUB_iff (isUB : ε → Prop) (x : SemM ε σ E α) (o : Orc) (s : σ) :
    ReachesUB isUB x o s ↔ SemB.ReachesUB isUB (ReaderT.run x o) s [] := by
  constructor
  · rintro ⟨l, e, s', h, hu⟩; exact ⟨e, s', l, T.view_nil_eq_some.mpr h, hu⟩
  · rintro ⟨e, s', l, h, hu⟩; exact ⟨l, e, s', T.view_nil_eq_some.mp h, hu⟩

/-- The behaviours of `x` in the any-behaviour reading, from `s` against the environment oracle
`env`: the internal oracle ranges over every value, and if the run under one of them reaches the
class every behaviour is possible. Behaviours are runs in `T` (result or outcome, final state,
trace, or the trace of a divergence). -/
def behAny (isUB : ε → Prop) (x : SemM ε σ E α) (env : Oracle) (s : σ) :
    T E (Except ε α × σ) → Prop :=
  BehAny (fun int => ReachesUB isUB x ⟨int, env⟩ s) (fun int => x.run ⟨int, env⟩ s)

/-- **The behaviours that `SemM.behAny` gives against an environment oracle** are those of
`SemB.behAny`, over the family of runs at the internal oracles with that environment oracle, from
the empty history. -/
theorem behAny_eq (isUB : ε → Prop) (x : SemM ε σ E α) (env : Oracle) (s : σ) :
    behAny isUB x env s = SemB.behAny isUB (fun int => ReaderT.run x ⟨int, env⟩) s [] := by
  funext b
  simp only [behAny, SemB.behAny, BehAny, reachesUB_iff]
  rfl

/-- **`behAny_iff_exc` on the semantic monad**: the behaviours that `SemM.behAny` gives against
every environment oracle meet a `Q` that rules out at least one behaviour iff at every oracle the
run does not reach the class and meets `Q`. `SemB.behAny_iff_exc` at each environment oracle. -/
theorem behAny_iff_exc (isUB : ε → Prop) (x : SemM ε σ E α) (s : σ)
    (Q : T E (Except ε α × σ) → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ env b, behAny isUB x env s b → Q b) ↔ (∀ o, ¬ ReachesUB isUB x o s ∧ Q (x.run o s)) := by
  have key : ∀ env, (∀ b, behAny isUB x env s b → Q b) ↔
      ∀ int, ¬ ReachesUB isUB x ⟨int, env⟩ s ∧ Q (x.run ⟨int, env⟩ s) := fun env => by
    simp only [behAny_eq, reachesUB_iff]
    exact SemB.behAny_iff_exc isUB _ s [] Q hQ
  exact ⟨fun h o => (key o.env).mp (h o.env) o.int, fun h env => (key env).mpr fun int => h _⟩

/-- A specification on behaviours, read off by `wp`: result or outcome, final state, trace. It reads
no oracle: a behaviour does not record the resolution of the internal choices that produced it, so a
specification of the behaviours that `SemM.behAny` gives can read only the behaviour (docs: effects
layer, "Time travel at every environment oracle"). -/
def spec (post : α → σ → List E → Prop) (EU : ε → σ → List E → Prop) (D : DivPost E) :
    T E (Except ε α × σ) → Prop :=
  fun b => wp b (fun p => pushExcept post EU p.1 p.2) D []

/-- `SemM.spec` is `SemB.spec` at the trace base, from the empty history. -/
theorem spec_eq (post : α → σ → List E → Prop) (EU : ε → σ → List E → Prop) (D : DivPost E) :
    spec post EU D = SemB.spec (B := T E) post EU D [] := rfl

/-- **The any-behaviour reading against a `wp`**: the behaviours of `x` in this reading, under every
environment oracle, meet an oracle-free specification that excludes at least one behaviour iff, at
every oracle, `x` meets it with the class excluded from the outcome postcondition.
`SemB.behAny_iff_wp` at each environment oracle. -/
theorem behAny_iff_wp (isUB : ε → Prop) (x : SemM ε σ E α) (s : σ) (post : α → σ → List E → Prop)
    (EU : ε → σ → List E → Prop) (D : DivPost E) (hQ : ∃ b, ¬ spec post EU D b) :
    (∀ env b, behAny isUB x env s b → spec post EU D b) ↔
      (∀ o, wp x (fun a _ => post a) (fun e s' h => ¬ isUB e ∧ EU e s' h, D) o s []) := by
  have key : ∀ env, (∀ b, behAny isUB x env s b → spec post EU D b) ↔
      ∀ int, wp x (fun a _ => post a) (fun e s' h => ¬ isUB e ∧ EU e s' h, D) ⟨int, env⟩ s [] :=
    fun env => by
      rw [behAny_eq, spec_eq]
      exact SemB.behAny_iff_wp (B := T E) isUB _ s [] post EU _ D (fun _ _ _ => Iff.rfl) hQ
  exact ⟨fun h o => (key o.env).mp (h o.env) o.int, fun h env => (key env).mpr fun int => h _⟩

/-- **An outcome postcondition that accepts the class is unsound under the any-behaviour reading**:
`throw e` with `isUB e` meets, at every oracle, every `wp` whose outcome postcondition is `True`,
yet its behaviours in this reading meet no non-trivial specification. `SemB.ub_post_true_unsound` at
each oracle for the first half, and for the second at one environment oracle, over the family of
runs at every internal oracle. -/
theorem ub_post_true_unsound (isUB : ε → Prop) (e : ε) (he : isUB e) (s : σ)
    (post : α → Assn σ E) (D : DivPost E) (Q : T E (Except ε α × σ) → Prop) (hQ : ∃ b, ¬ Q b) :
    (∀ o, wp (throw e : SemM ε σ E α) post (fun _ _ _ => True, D) o s []) ∧
      ¬ ∀ env b, behAny isUB (throw e : SemM ε σ E α) env s b → Q b :=
  ⟨fun o => (SemB.ub_post_true_unsound (B := T E) isUB e he s [] (fun a => post a o)
      (fun _ _ _ => True) D trivial Q hQ Orc.zero.int).1,
   fun h => (SemB.ub_post_true_unsound (B := T E) isUB e he s [] (fun a _ _ => True)
      (fun _ _ _ => True) D trivial Q hQ Orc.zero.int).2 (by
        have := h Orc.zero.env
        rw [behAny_eq] at this
        exact this)⟩

end SemM

end FVM
