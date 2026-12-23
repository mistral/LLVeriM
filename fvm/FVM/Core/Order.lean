/-!
# Order-theoretic base shared by every layer

The base layer's type class and instance (docs: base layer, "FVM.Core.Order"):
* `BindAdm m` — bind is admissible in its first argument; with `CCPO` and `MonoBind` it is what
  the iteration laws and the machine theorem need from a monad.
* `instMonoBindExceptTCCPO` — core's `MonoBind (ExceptT ε m)` restated over the order derived from
  `CCPO`, which instance synthesis otherwise fails to match.

**Credits.** A program's meaning in a monad built from transformers follows Moggi (1991) and Liang,
Hudak and Jones (1995); here the monad also carries an order, in which a run that never ends is the
bottom (docs: credits, "The base and iteration layers"). `CCPO` and `MonoBind` are Lean core's, from
`partial_fixpoint` (docs: credits, "Lean").
-/

open Lean.Order

namespace FVM

/-- Bind is admissible in its first argument. Holds for `Option`, and is lifted by `ExceptT`,
`StateT` and `ReaderT`. -/
class BindAdm (m : Type → Type) [Bind m] [∀ α, CCPO (m α)] : Prop where
  /-- For every continuation `k` and bound `c`, `x >>= k ⊑ c` is admissible in `x`: the motive of
  fixpoint induction on a least fixpoint that a bind follows. -/
  adm : ∀ {α β : Type} (k : α → m β) (c : m β), admissible (fun x : m α => x >>= k ⊑ c)

instance : BindAdm Option where
  adm _ _ := admissible_flatOrder (b := (none : Option _)) _ FlatOrder.rel.bot

instance {ε : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [BindAdm m] :
    BindAdm (ExceptT ε m) where
  adm k c := BindAdm.adm (m := m) (ExceptT.bindCont k) c

instance {σ : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [BindAdm m] :
    BindAdm (StateT σ m) where
  adm {α _} k c := admissible_pi_apply (β := fun _ : σ => m (α × σ))
    (fun s y => (y >>= fun p => k p.1 p.2) ⊑ c s) fun _ => BindAdm.adm _ _

instance {ρ : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [BindAdm m] :
    BindAdm (ReaderT ρ m) where
  adm {α _} k c := admissible_pi_apply (β := fun _ : ρ => m α)
    (fun r y => (y >>= fun a => k a r) ⊑ c r) fun _ => BindAdm.adm _ _

/-- Core's `MonoBind (ExceptT ε m)` is stated over a `PartialOrder` family that unification does
not match against `CCPO.toPartialOrder`, so a definition generic in `[∀ α, CCPO (m α)]
[MonoBind m]` fails to elaborate at `ExceptT ε Option`. This restates it over the order derived
from `CCPO`. -/
instance instMonoBindExceptTCCPO {ε : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)]
    [MonoBind m] :
    @MonoBind (ExceptT ε m) _ (fun α => (inferInstance : CCPO (ExceptT ε m α)).toPartialOrder) :=
  inferInstanceAs (MonoBind (ExceptT ε m))

end FVM
