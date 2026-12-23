import Equiv.Whole.RelF6AddrExceptSites
import Equiv.Whole.RelF6AddrExceptExamples
import Equiv.Whole.FreeZeroProvF6Examples

/-!
# Rule 6 for `RelF6AddrExceptSites`

The copies take `AddrAgreeExcept E` and an "outside `E`" premise. At the route's exemption
`E := ArgvAid ∨ R`, the second premise is what NoRelocObs supplies; the mutations show it binds.

* **Instance** `free_zero_route`: `addr?_zero_except` at `E := ArgvAid ∨ (· = 5)`, on
  `FreeZeroProvF6Examples.addr_zero_μ3`'s state (allocation `3` at Vellvm base `4096`, block at
  `4096`), with `hA` from F6's `AddrAgreeNoArgv` through `AddrAgreeExcept.of_noArgv`: LLVM2Lean's
  pointer related to `(0, some [3])` has address `0`.
* **Instance** `ptr_route`: `addrAt_of_except` at the same state and exemption, at the operand
  `(0, some [3])`.
* **Mutation** `free_zero_reloc`: drop `¬ E aid` at a relocated id. On `AddrExceptExamples`' route
  state (allocation `3 ∈ R` at Vellvm base `24`, LLVM2Lean address `24 + K`), `AddrAgreeExcept
  (ArgvAid ∨ R)` holds, yet the pointer related to `(0, some [3])` has address `K ≠ 0`: LLVM2Lean's
  `free` there is not the null free. This is NoRelocObs's free arm.
* **Mutation** `ptr_reloc`: the same state fails `AddrAgreeAt` at `(24, some [3])`, so the `ptrtoint`
  and `icmp` copies need their `NotExemptVal` premise (NoRelocObs's `ptrtoint`/`icmp` arm).
-/

namespace Equiv.Whole.RelF6.AddrExceptSitesExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples
open Equiv.Whole.RelF6.AddrExceptExamples (K R μR heapAt route_ok)
open Equiv.Whole.FreeZeroProvF6Examples (q0 addr_zero_μ3 not_argvAid_3)
open LLVM2Lean.IR (PPtr Ptr)
open Equiv.Ops.PtrIntAgree (AddrAgreeAt)
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The instance's exemption: `argv`, and an id (`5`) that the state does not map. -/
def E5 (a : N) : Prop := ArgvAid a ∨ a = N.ofNat 5

theorem mapped_μ3 : ∀ aid b base, (Equiv.Whole.RelF6.Examples.μ3At 4096).ι.blockOf aid = some (b, base) →
    ∃ k, (mem1 (blk .stack)).meta? b = some k := by
  intro aid b base hb
  simp only [Equiv.Whole.RelF6.Examples.μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
  split at hb
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, rfl⟩
  · cases hb

theorem hA_μ3 : AddrAgreeExcept E5 (Equiv.Whole.RelF6.Examples.μ3At 4096).ι (mem1 (blk .stack)) :=
  AddrAgreeExcept.of_noArgv addr_zero_μ3.1

theorem not_E5_3 : ¬ E5 (N.ofNat 3) := by
  rintro (h | h)
  · exact not_argvAid_3 h
  · revert h; decide

/-- **Instance**: `addr?_zero_except` at the route's exemption form. -/
theorem free_zero_route : (PPtr.val (q0 4096)).addr? (mem1 (blk .stack)) = some 0 :=
  Equiv.Whole.FreeZeroAddrF6.addr?_zero_except hA_μ3 mapped_μ3 addr_zero_μ3.2.1 not_E5_3 rfl

/-- **Instance**: `addrAt_of_except` at the operand `(0, some [3])`. -/
theorem ptr_route :
    AddrAgreeAt (Equiv.Whole.RelF6.Examples.μ3At 4096).ι (mem1 (blk .stack)) (Z.ofInt 0, some [N.ofNat 3]) :=
  Equiv.Sim.InstrF6Ptr.addrAt_of_except hA_μ3
    (v := .DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 3])))
    (fun p aid hv hp => by cases hv; cases hp; exact not_E5_3) _ rfl

/-- **Mutation: `¬ E aid` dropped at a relocated id.** The route's invariant holds, the pointer is
related to `(0, some [3])`, and its address is not `0`. -/
theorem free_zero_reloc :
    R (N.ofNat 3) ∧ AddrAgreeExcept (fun a => ArgvAid a ∨ R a) μR.ι (heapAt (24 + K)) ∧
      PtrRel μR.ι (Z.ofInt 0, some [N.ofNat 3]) (.val (q0 24)) ∧
      (PPtr.val (q0 24)).addr? (heapAt (24 + K)) ≠ some 0 :=
  ⟨rfl, route_ok.1, .alloc _ _ _ _ (by decide +kernel), by decide +kernel⟩

/-- **Mutation: `NotExemptVal` dropped.** At the relocated operand `(24, some [3])`, the route's
invariant holds and `AddrAgreeAt` fails. -/
theorem ptr_reloc :
    AddrAgreeExcept (fun a => ArgvAid a ∨ R a) μR.ι (heapAt (24 + K)) ∧
      ¬ AddrAgreeAt μR.ι (heapAt (24 + K)) (Z.ofInt 24, some [N.ofNat 3]) := by
  refine ⟨route_ok.1, fun h => ?_⟩
  have := h (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl
  revert this; decide +kernel

end Equiv.Whole.RelF6.AddrExceptSitesExamples
