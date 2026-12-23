import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.StoredInts

/-!
# An `i32` array stored as a pointer: the shared concrete fixture

Two global blocks of eight bytes aligned to 4, the second holding a pointer to the first (address
`0x10`), which loads of two `i32`s read as `[0x10, 0]`: an array whose bytes are a pointer's
fragments, not data bytes. `OwnTests/StoredInts.lean` (the readers over stored bytes),
`OwnTests/Writers.lean` (the writers by their values) and `OwnTests/Noalias.lean` (the exact
`noalias` check) test their contracts at it.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.OwnTests.FragMem

/-- **An `i32` array stored as a pointer**: two global blocks of eight bytes aligned to 4, the
second holding a pointer to the first (address `0x10`). -/
def fragMem : Mem :=
  globalsMem [{ size := 8, align := 4 }, { size := 8, align := 4, bytes := Ptr.frags (gptr 0) }]

/-- The array's pointer: the second block's start. -/
def fragPtr : Ptr := gptr 1

/-- The pointer's bytes, as loads of two `i32`s read them: the address `0x10`, low half first. -/
def ys : List (BitVec 32) := [0x10, 0]

/-- The bytes stored there (the pointer's eight fragments), as `storedBytes` reads them. -/
def fragBytes : List Byte := storedBytes fragMem fragPtr (ys.length * 4)

/-- The caller state: `fragMem`, nothing active. -/
def stFrag : St := { mem := fragMem }

section
variable {w : Who}

theorem fragMem_wf : fragMem.Wf := globalsMem_wf _ _

/-- The array as loads see it, writable. -/
theorem fragMem_intArrW : IntArrW fragMem 32 4 4 fragPtr ys := by decide +kernel

/-- The array as loads see it. -/
theorem fragMem_intArr : IntArr fragMem 32 4 4 fragPtr ys := fragMem_intArrW.1

/-- The stored bytes read as `ys` (`readsInts32_of_intArr`, from the array as loads see it). -/
theorem fragMem_reads : ReadsInts 32 (globOf fragMem) fragPtr fragBytes ys :=
  readsInts32_of_intArr fragMem_intArr (by decide) (by decide +kernel)

end

end BenchProofs.OwnTests.FragMem
