import Equiv.Whole.UBFreeOracleIndepAStepMemAcc
import Equiv.Whole.UBFreeOracleIndepAAuxGlob

/-!
# Oracle independence (A): reached address tables avoid the argv blocks

Proves `AddrsReach` (`UBFreeOracleIndepAStepMemAcc`):
in the setting, for the argv blocks `A` of a run (`ArgvBlocks`), every configuration `ReachL`
reaches has an address table with `AddrsA A`.

The proof is an induction on `ReachL`:
* `start`: `ArgvBlocks` gives `AddrsA A` of the set-up's state at the run's oracle;
* `step`: a continuing machine step of an F4 module keeps the address table (`addrs_step` of
  `UBFreeOracleIndepAAuxGlob`), at `DeclsBuiltin m` from the setting's correspondence.

**Status: proofs**. No new statement: `addrsReach : AddrsReach`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB

set_option autoImplicit false

/-- **Reached address tables avoid the argv blocks** (`AddrsReach`). -/
theorem addrsReach : AddrsReach := by
  intro m f args o A hC hB x hx
  obtain ⟨p, file, hs, -, -⟩ := id hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  induction hx with
  | start h => exact (hB o _ _ _ h).2.1
  | step _ hm ih => rw [UBFreeOracleIndepAAux.addrs_step hdb hm]; exact ih

/-! ## Rule 6

`AddrsA` has content: no address table avoids an `A` that holds the null block, so `AddrsReach`'s
conclusion fails there, and its `ArgvBlocks` premise is what excludes such `A` (the start case
reads `AddrsA A` from it). The empty `A` is avoided by every table. -/

/-- Mutation: the null block in `A` refutes `AddrsA A` at every table. -/
theorem not_addrsA_null (a : Addrs) : ¬ AddrsA [0] a := fun h => h.null (List.mem_singleton.2 rfl)

/-- Instance: every table avoids the empty `A`. -/
theorem addrsA_nil (a : Addrs) : AddrsA [] a :=
  ⟨List.not_mem_nil, fun _ _ => List.not_mem_nil, fun _ _ => List.not_mem_nil,
    fun _ _ => List.not_mem_nil, fun _ _ => List.not_mem_nil⟩

end Equiv.Whole.UBFreeOracleIndepAStepMem
