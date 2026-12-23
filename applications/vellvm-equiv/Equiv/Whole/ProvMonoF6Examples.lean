import Equiv.Whole.ProvMonoF6

/-!
# Rule 6 for `ProvMonoF6`

* `malloc_strict`: `provMono_handle_malloc`'s premise is met (a `malloc` of one byte returns, from any
  state), and the counter goes up by one there, so the bound is not vacuous.
* `push_interp`: `prov_le_of_mem`'s `memM_interp … = Ret …` premise is met by `MemPush` from any
  state.
* `not_provMono_reset`: the mutation. A computation that resets the counter (`upd_provenance p`)
  is not `ProvMono`, so the predicate rejects a decrease.
-/

namespace Equiv.Whole.ProvMonoF6

open Equiv.Ops Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- `malloc` of one poison byte returns from every state, with the counter one higher. -/
theorem malloc_strict (s : VState) :
    ∃ s' v, runMemE (malloc_bytes [Vellvm.Semantics.MemoryBytes.poison_memory_byte] 8) s =
        .raise_ret (s', v) ∧ s.state_provenance.toNat < s'.state_provenance.toNat := by
  refine ⟨_, _, runMemE_malloc_bytes s _ _, ?_⟩
  exact next_provenance_toNat_gt _

example (s : VState) : ∃ s' v, runMemE (malloc_bytes [Vellvm.Semantics.MemoryBytes.poison_memory_byte] 8) s =
    .raise_ret (s', v) ∧ s.state_provenance.toNat ≤ s'.state_provenance.toNat := by
  obtain ⟨s', v, h, -⟩ := malloc_strict s
  exact ⟨s', v, h, provMono_malloc_bytes _ _ s s' v h⟩

/-- `prov_le_of_mem`'s premise holds at `MemPush`, from every state. -/
theorem push_interp (s : VState) :
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := Vellvm.Semantics.LLVMEvents.MCFGEbot)
      (handle_memoryM Vellvm.Semantics.LLVMEvents.MemoryE.MemPush) s = ITree.Ret (s.push, ()) := by
  rw [memM_interp_eq_runMemE, runMemE_push]; rfl

example (s : VState) : s.state_provenance.toNat ≤ s.push.state_provenance.toNat :=
  prov_le_of_mem _ s _ _ (push_interp s)

/-- **Mutation**: resetting the counter to a value `p` is not `ProvMono` (run it from a state whose
counter is `next_provenance p`). -/
theorem not_provMono_reset (p : Vellvm.Semantics.Interfaces.Provenance.provenance) :
    ¬ ProvMono (upd_provenance p : Vellvm.Semantics.Interfaces.Memory.memM Unit) := by
  intro h
  let s0 : VState := ⟨empty_memory_stack, Vellvm.Semantics.Interfaces.Provenance.next_provenance p⟩
  let s1 : VState := ⟨empty_memory_stack, p⟩
  have h1 := h s0 s1 () rfl
  have h2 := next_provenance_toNat_gt p
  exact absurd h1 (Nat.not_le.2 h2)

end Equiv.Whole.ProvMonoF6
