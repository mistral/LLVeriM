import Std.WP

/-!
# Admissibility of partial-correctness triples (docs: program-logic layer, "FVM.Core.Logic.Admissible")

Fixpoint induction (`iter.fixpoint_induct`, and the `fixpoint_induct` of every `partial_fixpoint`
definition) proves a property of a least fixpoint only if the property is *admissible*: for every
chain whose elements all have it, the supremum of the chain has it too. The empty chain counts, so
an admissible property holds of the bottom. A triple `Triple x P Q E` is admissible in `x` when
its divergence postcondition accepts divergence from every state allowed by `P`: the bottom of the
monad is divergence, and on a flat order the supremum of a chain is its unique non-bottom element
(`admissible_flatOrder`, `Init/Internal/Order/Basic.lean:973`). A total-correctness triple, whose
divergence postcondition is `False`, is not admissible (`not_wp_total_of_diverges`); total
correctness is proved by well-founded induction instead (`FVM.Core.Logic.Floyd`).

`PartialWP m Pred EPred divOK` packages the fact for a monad `m` together with the side condition
`divOK P E` under which triples with precondition `P` and exception postcondition `E` are
admissible. The side condition is computed one transformer at a time, so one instance per
transformer gives admissibility for any monad built from `ReaderT`/`ExceptT`/`StateT` over
`Option` (such as `ReaderT ρ (ExceptT ε (StateT σ Option))`), or over any other base with an
instance, and for the block monad `BM := ExceptT (Label × Args) m`:

| monad | `divOK P E` |
|---|---|
| `Option` | `P → E ()`: from `P`, the divergence postcondition holds |
| `ExceptT ε m` | `divOK P E.2`: the `ε` component is unconstrained |
| `StateT σ m`, `ReaderT ρ m` | `∀ s, divOK (P s) E`: pointwise |

Over `Option`, partial correctness (`E = (EO, fun _ => True)`) makes the side condition
`∀ r s, P r s → True`, closed by `intros; trivial`.

**A base that keeps the events of a run that never ends.** The side condition relates `P` to `E`,
although over `Option` a condition on `E` alone would do, so that such a base can have an instance
too. There the divergence postcondition reads every event of a diverging run, those
recorded before it started included, and only the precondition describes those: the side
condition asks the divergence postcondition to be admissible after every history that `P`
allows. Partial correctness, whose
divergence postcondition accepts every run, meets it; total correctness does not. With such an
instance for a base `B`, every rule of the module tree holds at `ReaderT ρ (ExceptT ε (StateT σ B))`
and at the block monad over it.

This generalises admissibility proved by computing `wp` down to the `Option` base (`wp_stack_eq`,
in this module) to every monad built from the monads of the table.

**Credits.** `PartialWP` is modelled on Velvet's `WPPartial` (verse-lab/velvet `f0519f0`,
`Velvet/Core/Partial/Defs.lean:43-54`, instances `Partial/Instances.lean:111-201`), which descends
from Loom's partial monad algebras (`MAlgPartial`, `Loom/MonadAlgebras/Defs.lean:118-122`;
Gladshtein et al., POPL 2026, Def. 5.4). The instances are Velvet's (`Option` reading the
divergence postcondition at `()`, `ExceptT` its second component, `StateT`/`ReaderT` pointwise),
Velvet's `pre ⊑ div_pre div_post` is `divOK P E`, and `admissible_triple`/`admissible_triple_fun`
follow Velvet's `admissible_triple`/`admissible_pi_triple`. It generalises them: admissibility is
stated directly under the side condition `divOK`, instead of a condition on `wp` at the supremum
of every chain (`csup_lift`, for every postcondition) plus `wp ⊥ = div_pre`. The direct form is
what admits a base that keeps the events of a run that never ends, whose divergence postcondition
reads the whole trace of such a run (docs: credits, "The program-logic layer").
-/

open Lean.Order Std.WP

namespace FVM

/-- Partial-correctness triples of `m` are admissible in the monad's chain-complete order whenever
`divOK P E` holds: the divergence part of `E` accepts divergence from every state allowed by the
precondition `P`. `divOK` is an `outParam`, computed from the monad one transformer at a time.
After Velvet's `WPPartial` (docs: credits, "The program-logic layer"). -/
class PartialWP (m : Type → Type) (Pred EPred : outParam Type) [Monad m] [∀ α, CCPO (m α)]
    [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    (divOK : outParam (Pred → EPred → Prop)) : Prop where
  /-- Under `divOK P E`, `P ⊑ wp x post E` is admissible in `x`, for every postcondition `post`:
  the fact `admissible_triple` restates for triples. -/
  admissible_wp : ∀ {α : Type} (P : Pred) (post : α → Pred) (E : EPred), divOK P E →
    admissible (fun x : m α => P ⊑ wp x post E)

section Generic
variable {m : Type → Type} {Pred EPred : Type} [Monad m] [∀ α, CCPO (m α)]
  [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] {divOK : Pred → EPred → Prop}
  [PartialWP m Pred EPred divOK]

/-- A partial-correctness triple is admissible in its program. After Velvet's `admissible_triple`
(docs: credits, "The program-logic layer"). -/
theorem admissible_triple {α : Type} (P : Pred) (Q : α → Pred) (E : EPred) (hE : divOK P E) :
    admissible (fun x : m α => Triple x P Q E) :=
  fun c hc h => ⟨PartialWP.admissible_wp P Q E hE c hc fun x hx => (h x hx).le_wp⟩

/-- A family of partial-correctness triples is admissible in the function: the motive of
`iter.fixpoint_induct` for a loop, and of a recursive definition's fixpoint induction for a set of
contracts (one per call). After Velvet's `admissible_pi_triple`
(docs: credits, "The program-logic layer"). -/
theorem admissible_triple_fun {C α : Type} (P : C → Pred) (Q : C → α → Pred) (E : EPred)
    (hE : ∀ c, divOK (P c) E) :
    admissible (fun f : C → m α => ∀ c, Triple (f c) (P c) (Q c) E) :=
  admissible_pi_apply (β := fun _ => m α) (fun c x => Triple x (P c) (Q c) E)
    fun c => admissible_triple (P c) (Q c) E (hE c)

end Generic

/-! ## One instance per base and per transformer -/

/-- The base: `Option`'s order is flat with bottom `none`, and `wp none Q E = E ()`. -/
instance instPartialWPOption : PartialWP Option Prop (Unit → Prop) (fun P E => P → E ()) where
  admissible_wp {α} P post E hE :=
    admissible_flatOrder (b := (none : Option α)) (fun x => P ⊑ wp (FlatOrder.inner x) post E) hE

/-- `ExceptT` adds an exception component to the postcondition; its order is the base's at
`Except ε α`, and `wp x Q (EX, E) = wp x.run (pushExcept Q EX) E` (`ExceptT.wp_apply_eq`). -/
instance instPartialWPExceptT {ε : Type} {m : Type → Type} {Pred EPred : Type} [Monad m]
    [∀ α, CCPO (m α)] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] :
    PartialWP (ExceptT ε m) Pred ((ε → Pred) × EPred) (fun P E => divOK P E.2) where
  admissible_wp {α} P post E hE :=
    PartialWP.admissible_wp (m := m) (α := Except ε α) P (pushExcept post E.1) E.2 hE

/-- `StateT`: the order and the precondition are pointwise in the initial state. -/
instance instPartialWPStateT {σ : Type} {m : Type → Type} {Pred EPred : Type} [Monad m]
    [∀ α, CCPO (m α)] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] :
    PartialWP (StateT σ m) (σ → Pred) EPred (fun P E => ∀ s, divOK (P s) E) where
  admissible_wp {α} P post E hE := by
    change admissible fun x : StateT σ m α => ∀ s, P s ⊑ wp (x s) (fun (a, s') => post a s') E
    exact admissible_pi_apply (β := fun _ : σ => m (α × σ))
      (fun s y => P s ⊑ wp y (fun (a, s') => post a s') E)
      fun s => PartialWP.admissible_wp (P s) _ E (hE s)

/-- `ReaderT`: the order and the precondition are pointwise in the reader value. -/
instance instPartialWPReaderT {ρ : Type} {m : Type → Type} {Pred EPred : Type} [Monad m]
    [∀ α, CCPO (m α)] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] :
    PartialWP (ReaderT ρ m) (ρ → Pred) EPred (fun P E => ∀ r, divOK (P r) E) where
  admissible_wp {α} P post E hE := by
    change admissible fun x : ReaderT ρ m α => ∀ r, P r ⊑ wp (x r) (fun a => post a r) E
    exact admissible_pi_apply (β := fun _ : ρ => m α)
      (fun r y => P r ⊑ wp y (fun a => post a r) E)
      fun r => PartialWP.admissible_wp (P r) _ E (hE r)

/-! ## Reading a `wp` on `ReaderT ρ (ExceptT ε (StateT σ Option))`

The monad a language takes over the `Option` base: its `wp` is a case analysis of the run.
-/

/-- `wp` on `ReaderT ρ (ExceptT ε (StateT σ Option))`, computed down to the base: divergence
(`none`) meets the divergence postcondition, an exception meets the outcome postcondition at the
state of the throw, a return meets `Q`. -/
theorem wp_stack_eq {ρ ε σ α : Type} (x : ReaderT ρ (ExceptT ε (StateT σ Option)) α)
    (Q : α → ρ → σ → Prop) (E : (ε → σ → Prop) × (Unit → Prop)) (r : ρ) (s : σ) :
    wp x Q E r s = (match (x r).run s with
      | none => E.2 ()
      | some (.ok a, s') => Q a r s'
      | some (.error e, s') => E.1 e s') := by
  show wp (Prog := Option (Except ε α × σ)) ((x r).run s)
    (fun p => pushExcept (fun a => Q a r) E.1 p.1 p.2) E.2 = _
  cases (x r).run s with
  | none => rfl
  | some p => obtain ⟨_ | _, _⟩ := p <;> rfl

/-- A run that diverges from `r, s` violates every total-correctness triple (divergence
postcondition `fun _ => False`) whose precondition holds at `r, s`, so admissibility genuinely
needs the divergence postcondition to accept divergence (the bottom of this monad diverges from
every reader value and state). -/
theorem not_wp_total_of_diverges {ρ ε σ α : Type} {x : ReaderT ρ (ExceptT ε (StateT σ Option)) α}
    {r : ρ} {s : σ} (hdiv : (x r).run s = none) (Q : α → ρ → σ → Prop) (EO : ε → σ → Prop) :
    ¬ wp x Q (EO, fun _ => False) r s := by
  rw [wp_stack_eq, hdiv]; exact id

end FVM
