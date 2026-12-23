import LLVM2Lean.IR.Own.Writers64
import LLVM2Lean.IR.Own.Concrete

/-!
# Writers of 64-bit elements over stored bytes: the specifications apply at concrete states

`IR/Own/Writers64.lean` owns a writer's 64-bit array by its values (`ownReadsG _ 64`). Each
specification over it is shown here to apply at a concrete state with a well-formed memory
(`Applies`, `concrete_applies`), at **a one-element 64-bit array stored as a pointer** (`ptrMem`: two
global blocks of eight bytes aligned to 8, the second holding a pointer to the first, whose eight
fragments a `load i64` or a `load double` reads as the address `0x10`), whose bytes are not data
bytes:

* the array owned by its values from `IntArrW`, and back to `IntArrW` (`own_ownReadsG_of_intArrW`,
  `intArrW_of_ownReads`, `IR/Own/Writers.lean`, at 64 bits);
* the load of element 0 (`ltripleL_loadInt64R`) and the store of a `double` into it
  (`ltripleL_storeDoubleR`, the bits of `1.5`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel

namespace BenchProofs.OwnTests.Writers64

export FVM.Memory (Applies)

/-- **A 64-bit array stored as a pointer**: two global blocks of eight bytes aligned to 8, the
second holding a pointer to the first (address `0x10`). -/
def ptrMem : Mem :=
  globalsMem [{ size := 8, align := 8 }, { size := 8, align := 8, bytes := Ptr.frags (gptr 0) }]

/-- The array's pointer: the second block's start. -/
def ptrP : Ptr := gptr 1

/-- The caller state: `ptrMem`, nothing active. -/
def stP : St := { mem := ptrMem }

/-- The pointer's eight bytes read as one 64-bit element: the address. -/
def zs : List (BitVec 64) := [0x10]

/-- The state's fact the specifications take: the snapshot's global records. -/
def ΦB (s : St) : Prop := (globOf s.mem).blocks = (globOf ptrMem).blocks

instance (s : St) : Decidable (ΦB s) := inferInstanceAs (Decidable (_ = _))

section
variable {w : Who}

theorem ptrMem_wf : ptrMem.Wf := globalsMem_wf _ _

/-- The pointer's bytes as a writable 64-bit array. -/
theorem ptrMem_intArrW64 : IntArrW ptrMem 64 8 8 ptrP zs := by decide +kernel

/-- **The pointer's bytes, owned by the 64-bit value they read as**, with the write guards. -/
theorem own_ptr64 : own (ownReadsG ptrMem 64 ptrP Perm.full .write 8 zs) ptrMem :=
  own_ownReadsG_of_intArrW ptrMem_intArrW64 (by decide) (by decide +kernel)

/-- The same, without the guards. -/
theorem own_ptr64_vals : own (ownReads ptrMem 64 ptrP Perm.full zs) ptrMem :=
  own_mono (fun _ h => h.2) own_ptr64

/-- **Back to `IntArrW`**: the owned array by its values, with its write guards. -/
example : IntArrW ptrMem 64 8 8 ptrP zs := intArrW_of_ownReads ptrMem_wf own_ptr64 rfl

theorem ΦB_keep (s : St) (m : Mem) (h : ΦB s) (hg : glob m = glob (stL.get s)) :
    ΦB (stL.set m s) :=
  (congrArg Glob.blocks hg).trans h

-- the pointer's bytes owned by their 64-bit value, with their guards or alone
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first | exact own_ptr64 | exact own_ptr64_vals)

/-- **The load of element 0** of the pointer's bytes by their value. -/
theorem loadInt64R_applies :
    Applies (ltripleL_loadInt64R (m₀ := ptrMem) (a := ptrP) (π := Perm.full)
      (acc := .write) ΦB (fun _ h => h) zs 0 MProp.emp (fun _ _ _ _ => False) DivPost.total
      (by decide) (by decide) rfl) stP := by
  concrete_applies

/-- **The store of `1.5` into element 0**, as a `store double`. -/
theorem storeDoubleR_applies :
    Applies (ltripleL_storeDoubleR (m₀ := ptrMem) (a := ptrP) ΦB (fun _ h => h) ΦB_keep zs 0
      (.int 64 (.val 0x3FF8000000000000)) MProp.emp (fun _ _ _ _ => False) DivPost.total
      (by decide) (by decide) rfl (by simp)) stP := by
  concrete_applies

end

end BenchProofs.OwnTests.Writers64
