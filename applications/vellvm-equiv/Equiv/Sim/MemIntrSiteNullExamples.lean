import Equiv.Sim.MemIntrSiteNull

/-! # Rule-6 examples

The C cases' semantic content on both sides, at concrete lengths:
* instance (`.len0`): `memset(poison, 0, 0)` returns with the state unchanged on Vellvm, and
  `memset(null, v, 0)` is `.ok` with memory unchanged on LLVM2Lean;
* mutation (`.null`): the same calls at length `1` are UB on both sides, so the length-`0`
  exception is what the `.len0` case adds and not a general fact about bad pointers. -/

namespace Equiv.Sim.MemIntrSiteNullExamples
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Bridge (VState MemMap PtrMap)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Sim.MemIntrSite Equiv.Sim.MemIntrSiteNull

abbrev len64 (k : Z) : Vellvm.Numeric.Integers.bit_int 64 := Vellvm.Semantics.VellvmIntegers.repr k
abbrev vol0 : Vellvm.Numeric.Integers.bit_int 1 := Vellvm.Semantics.VellvmIntegers.repr 0

theorem unsigned_len64_0 : (Vellvm.Numeric.Integers.unsigned 64 (len64 0)).toInt.toNat = 0 := by decide +kernel
theorem unsigned_len64_1 : (Vellvm.Numeric.Integers.unsigned 64 (len64 1)).toInt.toNat = 1 := by decide +kernel

/-- Instance (Vellvm, `.len0`): `memset(poison, poison, 0)` returns, state unchanged. -/
theorem vellvm_memset_poison_len0 (σ : VState) :
    Equiv.Ops.runMemE (handle_memset [.DVALUE_Poison, .DVALUE_Poison, .DVALUE_I 64 (len64 0),
      .DVALUE_I 1 vol0]) σ = .raise_ret (σ, ()) :=
  runMemE_memset_len0 σ _ _ (.inl rfl) (.inr rfl) _ _ _ _ unsigned_len64_0

/-- Mutation (Vellvm, `.null`): the same call at length `1` is UB. -/
theorem vellvm_memset_poison_len1 (σ : VState) :
    ∃ e, Equiv.Ops.runMemE (handle_memset [.DVALUE_Poison, .DVALUE_Poison, .DVALUE_I 64 (len64 1),
      .DVALUE_I 1 vol0]) σ = .raise_ub e :=
  (runMemE_memset_poisonDst σ _ (.inr rfl) _ _ _ _).2 (by rw [unsigned_len64_1]; decide)

/-- Mutation (Vellvm, `.null`): `memset` at length `1` through a pointer with empty provenance
(`null`) is UB, at any related state. -/
theorem vellvm_memset_null_len1 (σ : VState) {μ m} (hrel : Equiv.Bridge.MemRel μ σ m) :
    ∃ e, Equiv.Ops.runMemE (handle_memset [.DVALUE_Pointer ((0 : Z), some []), .DVALUE_Poison,
      .DVALUE_I 64 (len64 1), .DVALUE_I 1 vol0]) σ = .raise_ub e :=
  runMemE_memset_bad_ub σ _ _ (.inr ⟨0, rfl⟩) (.inr rfl) _ _ _ _ (by rw [unsigned_len64_1]; decide) hrel

/-- Instance (LLVM2Lean, `.len0`): `memset(null, v, 0)` is `.ok`, memory unchanged. -/
theorem l2l_memset_null_len0 (mm : LLVM2Lean.IR.Mem) (v : LLVM2Lean.IR.PVal 8) :
    mm.memset (.val ⟨0, 0, []⟩) v 0 = .ok mm := memset_len0 mm _ v

/-- Mutation (LLVM2Lean, `.null`): the same call at length `1` is UB. -/
theorem l2l_memset_null_len1 (mm : LLVM2Lean.IR.Mem) (v : LLVM2Lean.IR.PVal 8) :
    ∃ why, mm.memset (.val ⟨0, 0, []⟩) v 1 = .error (.ub why) :=
  memset_bad_ub mm _ (.inr ⟨0, [], rfl⟩) v 1 (by decide)

/-- Mutation (LLVM2Lean, `.null`): `memcpy` at length `1` from `null` into `poison`'s partner
(any pointer) is UB. -/
theorem l2l_memcpy_null_src_len1 (mm : LLVM2Lean.IR.Mem) (p : LLVM2Lean.IR.Ptr) :
    ∃ why, mm.memcpy (.val p) (.val ⟨0, 0, []⟩) 1 = .error (.ub why) :=
  memcpy_bad_ub mm _ _ (.inr ⟨.inr ⟨p, rfl⟩, .inr ⟨0, [], rfl⟩⟩) 1 (by decide)

end Equiv.Sim.MemIntrSiteNullExamples
