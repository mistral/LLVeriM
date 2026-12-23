import LLVM2Lean.IR.Spec.MemModel.OS
import LLVM2Lean.IR.Spec.KeepsOs
import LLVM2Lean.IR.CallKept.Heap

/-!
# Call contracts beside the OS state

A call in a module without system calls (`Module.noOsCalls`) keeps the process's OS state
(`Module.call_keepsOs`, `IR/Spec/KeepsOs.lean`), so a contract
of a call proved about the memory (through `stL`) or about the heap (through `heapL`) is a
contract about the memory and the OS state, read in their product (`stOsL`, `heapOsL`,
`IR/Spec/MemModel/OS.lean`), with no change to its proof: `Module.call_withOs` and
`Module.call_withOsH`. A rule about calls lifts the same way, applied first (`Module.call_rule`,
`Module.call_rule_heap`, then the lift). An assertion about the OS state is then a separate
resource of the product (`MProp.inr`), framed around the call.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM LLVM2Lean.IR.MemInst FVM.Memory MemModel MProp
open scoped FVM.Memory.Product

variable {w : Who} {cfg : SemCfg} {m : Module} {c : CallTarget}
  {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
  {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
  {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}

/-- **A call's contract about the memory is one about the memory and the OS state**, every
assertion read in the product, in a module without system calls. -/
theorem Module.call_withOs (hm : m.noOsCalls = true)
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple stOsL (Module.call cfg m c) P.inl (fun v => (Q v).inl) QE.inl D :=
  LTriple.withOs (Module.call_keepsOs (w := w) cfg m hm c) h

/-- **A call's contract about the heap is one about the heap and the OS state**, every assertion
read in the product, in a module without system calls. -/
theorem Module.call_withOsH (hm : m.noOsCalls = true)
    (h : LTriple heapL (Module.call cfg m c) P Q QE D) :
    LTriple heapOsL (Module.call cfg m c) P.inl (fun v => (Q v).inl) QE.inl D :=
  LTriple.withOsH (Module.call_keepsOs (w := w) cfg m hm c) h

end LLVM2Lean.IR
