import FVM.Libraries.Memory.Product
import FVM.Libraries.OS.Model
import FVM.Core.Memory.Pres
import LLVM2Lean.IR.Spec.MemModel.Split

/-!
# The OS state as a second memory beside LLVM's

The semantic state holds the process's OS state in a field of its own (`StG.os`), beside the
memory (`StG.mem`). The OS state is a memory model of FVM's memory layer (`FVM.OS.Model`: one
block per kernel object, its one cell the object's contents;
fvm docs: operating system, "The OS state as a memory"), so a program logic owns the kernel's
objects as it owns the program's memory. This module joins the two into one memory, the product
of FVM's library `Memory.Product` (fvm docs: memory products, "One lens onto two memories"):

* **The lens** `osL : Lens St (OS.State PosixExt)` (`StG.os`, `StG.setOs`), disjoint from the
  memory lens `stL` and from the heap lens `heapL`, their writes commuting (two fields of `StG`,
  or a field of `StG.mem` and one of `StG`).
* **The pairs** `stOsL := Lens.pair stL osL` and `heapOsL := Lens.pair heapL osL`, onto the
  product of the memory (or the heap) and the OS state, whose memory model is `MemModel.prod`
  (under `open scoped FVM.Memory.Product`).
* **The lifts.** A local triple through `stL` (or `heapL`) of a program that keeps the OS state
  (`Fixes StG.os`) is a local triple through the pair, every assertion read in the product
  (`LTriple.withOs`, `LTriple.withOsH`; fvm docs: memory products, "Lifting triples"); a memory
  request keeps it by disjointness (`fixesOs_memOp`, `fixesOs_memOpH`).
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory MemModel MProp
open scoped FVM.Memory.Product

/-! ## The lens onto the OS state -/

/-- **The lens from the semantic state to its OS state.** -/
def osL : Lens St (OS.State PosixExt) where
  get := StG.os
  set o s := s.setOs o
  get_set _ _ := rfl
  set_get s := by cases s; rfl
  set_set _ _ _ := rfl

/-- The memory and the OS state are disjoint parts of the state. -/
theorem stL_osL_disjoint : LensDisjoint stL osL := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the memory and writing the OS state commute (two fields of `StG`). -/
theorem stL_osL_comm (m : Mem) (o : OS.State PosixExt) (s : St) :
    stL.set m (osL.set o s) = osL.set o (stL.set m s) := rfl

/-- The heap and the OS state are disjoint parts of the state. -/
theorem heapL_osL_disjoint : LensDisjoint heapL osL := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the heap and writing the OS state commute. -/
theorem heapL_osL_comm (h : Heap) (o : OS.State PosixExt) (s : St) :
    heapL.set h (osL.set o s) = osL.set o (heapL.set h s) := rfl

/-- The oracle counters lie outside the OS state (what `LTriple.decode` needs). -/
theorem osL_setTicks (s : St) (t : Ticks) : osL.get (HasTicks.setTicks s t) = osL.get s := rfl

/-! ## The pairs -/

/-- **The memory and the OS state, as one memory.** -/
def stOsL : Lens St (Mem × OS.State PosixExt) := Lens.pair stL osL stL_osL_disjoint stL_osL_comm

/-- **The heap and the OS state, as one memory.** -/
def heapOsL : Lens St (Heap × OS.State PosixExt) :=
  Lens.pair heapL osL heapL_osL_disjoint heapL_osL_comm

/-- The thread's stack lies outside the heap and the OS state (`LTriple.memOpT`'s thread lens). -/
theorem heapOsL_stackL_disjoint : LensDisjoint heapOsL stackL :=
  Lens.pair_disjoint heapL_stackL_disjoint ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## The lifts -/

section Lift

variable {α : Type} {x : M α} {D : DivPost Event}

/-- **A memory request keeps the OS state.** -/
theorem fixesOs_memOp {β : Type} (o : Op β) : Fixes StG.os (memOp stL id o : M β) :=
  MemPres.fixes (MemPres.memOp_disjoint stL_osL_disjoint id o)

/-- **A heap request keeps the OS state.** -/
theorem fixesOs_memOpH {β : Type} (o : HOp β) : Fixes StG.os (memOp heapL id o : M β) :=
  MemPres.fixes (MemPres.memOp_disjoint heapL_osL_disjoint id o)

/-- **A triple about the memory is a triple about the memory and the OS state**, every assertion
read in the product, when the program keeps the OS state (`LTriple.inl`). -/
theorem LTriple.withOs {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    (hK : Fixes StG.os x) (h : LTriple stL x P Q QE D) :
    LTriple stOsL x P.inl (fun v => (Q v).inl) QE.inl D :=
  FVM.Memory.LTriple.inl (MemPres.of_fixes hK) h

/-- **A triple about the heap is a triple about the heap and the OS state**, every assertion read
in the product, when the program keeps the OS state (`LTriple.inl`). -/
theorem LTriple.withOsH {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    (hK : Fixes StG.os x) (h : LTriple heapL x P Q QE D) :
    LTriple heapOsL x P.inl (fun v => (Q v).inl) QE.inl D :=
  FVM.Memory.LTriple.inl (MemPres.of_fixes hK) h

end Lift

end LLVM2Lean.IR.MemInst
