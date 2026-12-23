import Equiv.Sim.InstrF6Store

/-!
# Rule 6 for `InstrF6Store.StoreFragFacing` (the `hfr` premise of `MemF6.store`)

* **Instance:** a scalar `store ptr` of a pointer into an allocation (`PtrRel.alloc`, a `.val`
  pointer on LLVM2Lean's side) satisfies `StoreFragFacing` (`storeFragFacing_ptr`): every byte
  LLVM2Lean writes is a fragment.
* **Mutation:** the same Vellvm pointer bytes against LLVM2Lean's provenance-free pointer
  (`PtrRel.noprovNil`, `.ptr (.noprov _)`) do not satisfy it: LLVM2Lean writes data bytes
  (`Bytes.ofRaw`), not fragments. This is the case `valNoprov w = false` excludes in
  `SerFragFacing`, so that hypothesis is needed there.
-/

namespace Equiv.Sim.InstrF6StoreExamples
set_option autoImplicit false

open Equiv.Sim.InstrF6Store Equiv.Ops Equiv.Bridge
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Instance: a `ptr` store of an allocation's pointer (`PtrRel.alloc`, a `.val` pointer). -/
example : StoreFragFacing (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 16, some [1]))) (.ptr 0)
    (.ptr (.val ⟨2, 0, []⟩)) := storeFragFacing_ptr _ _

/-- Mutation: the same Vellvm pointer byte against LLVM2Lean's provenance-free pointer
(`PtrRel.noprovNil`, which `valNoprov w = false` excludes) faces `.bits`, not a fragment. -/
example : ¬ StoreFragFacing (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 16, some []))) (.ptr 0)
    (.ptr (.noprov (BitVec.ofInt 64 16) none false)) := by
  intro h
  have hd : dvalue_to_memory_bytes (.DTYPE_Base .DTYPE_Pointer)
      (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 16, some []))) none = .raise_ret
      (((List.map (fun j => baseGen (.DVALUE_Pointer (Z.ofInt 16, some [])) (N.ofNat j))
        (List.range (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
          (.DTYPE_Base .DTYPE_Pointer)).toNat)).reverse ++ []).reverseAux []) := by
    simp only [dvalue_to_memory_bytes, base_acc]
    rfl
  have := h _ hd 0
  simp [baseGen, LLVM2Lean.IR.encode, LLVM2Lean.IR.PPtr.encode,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp] at this
  obtain ⟨q, j, as, he⟩ := this (by decide) trivial
  simp [LLVM2Lean.IR.Bytes.ofRaw] at he

end Equiv.Sim.InstrF6StoreExamples
