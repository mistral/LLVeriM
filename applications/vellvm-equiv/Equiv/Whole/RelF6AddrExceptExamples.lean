import Equiv.Whole.RelF6AddrExcept
import Equiv.Ops.MemF3Examples

/-!
# Rule 6 for `AddrAgreeExcept` / `RelocAgree`

The relocation route's configuration in one block: allocation `3` (a `malloc` block, not `argv`'s) at
Vellvm base `24` (≡ 8 mod 16), placed by LLVM2Lean at `24 + K` with the constant
`K = 2^46 + 2^34 + 8`.

* Instance: the route's pair holds there, `AddrAgreeExcept (ArgvAid ∨ R)` and `RelocAgree R K` with
  `R := (· = 3)` (`route_ok`), and `addr_cases` reads the block's address back (`route_addr`).
* Mutations: the same memory breaks `AddrAgreeNoArgv` (`noArgv_fails`: the exemption is
  what lets the relocated block in), and `RelocAgree` at the wrong constant `K - 16`
  (`reloc_wrongK_fails`) or at `K` with an unrelocated block at Vellvm's base (`reloc_unmoved_fails`).
-/

namespace Equiv.Whole.RelF6.AddrExceptExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

/-- The relocation constant: `≡ 8 mod 16`, above `argv`. -/
def K : Int := 2 ^ 46 + 2 ^ 34 + 8

/-- The relocated allocations of the example: only `3`. -/
def R (a : N) : Prop := a = N.ofNat 3

instance : DecidablePred R := fun a => inferInstanceAs (Decidable (a = N.ofNat 3))

/-- Allocation `3` at block `1`, Vellvm base `24`. -/
def μR : MemMap := MemMap.ofList [(3, 1, Z.ofInt 24)] [(3, 4)] []

/-- A `malloc` block at LLVM2Lean address `a`. -/
def heapAt (a : Int) : Mem := mem1 { blk (.heap .malloc) with addr := BitVec.ofInt 64 a }

theorem blockOf_μR {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    (h : μR.ι.blockOf aid = some (b, base)) : aid = N.ofNat 3 ∧ b = 1 ∧ base = Z.ofInt 24 := by
  simp only [μR, MemMap.ofList, PtrMap.ofList, List.find?] at h
  split at h
  · rename_i he
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at he; exact ⟨by subst he; rfl, rfl, rfl⟩
  · cases h

theorem not_argv3 : ¬ ArgvAid (N.ofNat 3) := by unfold ArgvAid; decide

/-- **Instance**: the relocated block satisfies the route's pair. -/
theorem route_ok :
    AddrAgreeExcept (fun a => ArgvAid a ∨ R a) μR.ι (heapAt (24 + K)) ∧
      RelocAgree R K μR.ι (heapAt (24 + K)) := by
  refine ⟨fun aid b base k hE hb _ => ?_, fun aid b base k _ hb hk => ?_⟩
  · obtain ⟨rfl, -, -⟩ := blockOf_μR hb
    exact absurd (.inr rfl) hE
  · obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
    simp only [heapAt, mem1, Mem.meta?] at hk
    cases hk; rfl

/-- `addr_cases` at the instance: block `1`'s address is Vellvm's base plus `K`. -/
theorem route_addr {k : BlockMeta} (hk : (heapAt (24 + K)).meta? 1 = some k) :
    k.addr = BitVec.ofInt 64 ((Z.ofInt 24).toInt + K) := by
  have := addr_cases route_ok.1 route_ok.2 not_argv3 (aid := N.ofNat 3) (base := Z.ofInt 24)
    (by decide +kernel) hk
  rwa [ite_eq_left (show R (N.ofNat 3) from rfl)] at this

/-- **Mutation**: F6's current invariant (`argv` exempt only) fails at the relocated block. -/
theorem noArgv_fails : ¬ AddrAgreeNoArgv μR.ι (heapAt (24 + K)) := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 24) _ not_argv3 (by decide +kernel) rfl
  revert this; decide +kernel

/-- **Mutation**: `RelocAgree` at another constant (`K - 16`, also ≡ 8 mod 16) fails. -/
theorem reloc_wrongK_fails : ¬ RelocAgree R (K - 16) μR.ι (heapAt (24 + K)) := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl
  revert this; decide +kernel

/-- **Mutation**: a relocated id whose block stayed at Vellvm's base breaks `RelocAgree`, while
`AddrAgreeNoArgv` holds there. -/
theorem reloc_unmoved_fails :
    AddrAgreeNoArgv μR.ι (heapAt 24) ∧ ¬ RelocAgree R K μR.ι (heapAt 24) := by
  refine ⟨fun aid b base k _ hb hk => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
    simp only [heapAt, mem1, Mem.meta?] at hk
    cases hk; rfl
  · have := h (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl
    revert this; decide +kernel

end Equiv.Whole.RelF6.AddrExceptExamples
