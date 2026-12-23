/-!
# `tryCatch` around a recursive call (docs: iteration layer, "FVM.Core.Iteration.Combinators")

`partial_fixpoint` proves monotonicity through `bind`, `map`, `seq` and the monadic traversals only,
so a recursive call under `tryCatch` (a caller catching its callee's exceptions) is rejected. With
the handler fixed, catching is a bind of the protected computation's run, hence monotone for any
`MonoBind` base: no flat order is needed, so it holds over any base, not only a flat one like
`Option`. `FVM.Tests.Core.Iteration.TryCatchRejected` checks that, without these lemmas,
`partial_fixpoint` rejects such a definition.

Two registered lemmas: for `ExceptT ε m` and for a reader around it (`ReaderT ρ (ExceptT ε m)`).
Both are stated over the order derived from `CCPO`, the one `partial_fixpoint` asks about; over
`∀ α, PartialOrder (m α)` the tactic cannot unify the order family (the problem of the `MonoBind`
bridge in `FVM/Core/Order.lean`). `withReader` around a
recursive call is `monotone_withReader` (`FVM/Core/IterMorph.lean`).
-/

open Lean.Order

namespace FVM

variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {ε α : Type}

/-- Catching with a fixed handler is monotone in the protected computation: it binds the run. -/
theorem _root_.ExceptT.tryCatch_mono {x y : ExceptT ε m α} (h : ε → ExceptT ε m α) (hxy : x ⊑ y) :
    tryCatch x h ⊑ tryCatch y h :=
  MonoBind.bind_mono_left (m := m) hxy

/-- `tryCatch` over `ExceptT ε m` with a fixed handler, for `partial_fixpoint`. -/
@[partial_fixpoint_monotone]
theorem monotone_tryCatch_ExceptT {γ : Sort _} [PartialOrder γ] (f : γ → ExceptT ε m α)
    (h : ε → ExceptT ε m α)
    (hf : @monotone _ _ _ (inferInstance : CCPO (ExceptT ε m α)).toPartialOrder f) :
    @monotone _ _ _ (inferInstance : CCPO (ExceptT ε m α)).toPartialOrder
      (fun x => tryCatch (f x) h) :=
  fun _ _ hxy => _root_.ExceptT.tryCatch_mono h (hf _ _ hxy)

/-- `tryCatch` over a reader around `ExceptT ε m`: the order is pointwise in the reader value, and
at each one the catch is `ExceptT`'s. -/
@[partial_fixpoint_monotone]
theorem monotone_tryCatch_ReaderT {γ : Sort _} [PartialOrder γ] {ρ : Type}
    (f : γ → ReaderT ρ (ExceptT ε m) α) (h : ε → ReaderT ρ (ExceptT ε m) α)
    (hf : @monotone _ _ _ (inferInstance : CCPO (ReaderT ρ (ExceptT ε m) α)).toPartialOrder f) :
    @monotone _ _ _ (inferInstance : CCPO (ReaderT ρ (ExceptT ε m) α)).toPartialOrder
      (fun x => tryCatch (f x) h) :=
  fun _ _ hxy r => _root_.ExceptT.tryCatch_mono (fun e => h e r) (hf _ _ hxy r)

end FVM
