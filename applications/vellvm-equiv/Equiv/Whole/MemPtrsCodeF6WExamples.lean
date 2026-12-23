import Equiv.Whole.MemPtrsCodeF6W
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.F6Mutations

/-!
# Rule 6 for `MemPtrsCodeF6W`

* Instance: `sir_store_ok.ll` (an F6 program that stores a pointer and reloads it) has
  `MemPtrsCode6 … true` at every function table, from `memPtrsCode6_of_inF6W` with its `InF6`
  (`F6Corpus.inF6_sir_store_ok`) and `NoWildAccess` (`F6RunHypInstClauses.noWildAccess_so`).
* Mutation (the premise is not vacuous): `wild_inside.ll` is `InF6` but fails `NoWildAccess`
  (`F6Mutations.not_noWildAccess_wild_inside`), so `memPtrsCode6_of_inF6W` does not apply to it.
* Mutation (why the copy case needs it): a copy source with the wildcard provenance fails
  `CopyOk6`'s per-source clause, which is what `copyOk6_ofW` gets from `¬ BadWild` instead.
-/

namespace Equiv.Whole.MemPtrsCodeF6WExamples

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (MemMap VOnly)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- Instance: `MemPtrsCode6 sir_store_okP F true`. -/
example (F : Equiv.Whole.RunHypF3.FTab) :
    Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 Equiv.Whole.F6Corpus.sir_store_okP F true :=
  Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_inF6W Equiv.Whole.F6Corpus.inF6_sir_store_ok
    Equiv.Whole.F6RunHypInstClauses.noWildAccess_so F

/-- Mutation: an `InF6` program on which the `NoWildAccess` premise fails. -/
example : Equiv.Fragment.InF6 Equiv.Whole.F6Corpus.wild_insideP ∧
    ¬ Equiv.Whole.F6.NoWildAccess Equiv.Whole.F6Corpus.wild_insideP :=
  ⟨Equiv.Whole.F6Corpus.inF6_wild_inside, Equiv.Whole.F6Mutations.not_noWildAccess_wild_inside⟩

/-- Mutation: a wildcard copy source fails `CopyOk6`'s per-source clause (at every `μ`). -/
example (μ : MemMap) :
    ¬ (((Z.ofInt 16, none) : Equiv.Bridge.VPtr).2 = some [] ∨
      ∃ aid, ((Z.ofInt 16, none) : Equiv.Bridge.VPtr).2 = some [aid] ∧ ¬ VOnly μ.ι μ.vo aid) := by
  rintro (h | ⟨aid, h, -⟩) <;> cases h

end Equiv.Whole.MemPtrsCodeF6WExamples
