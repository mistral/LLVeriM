import LLVM2Lean.IR.Own.GepSigned
import LLVM2Lean.IR.Own.Concrete

/-!
# Tests for `IR/Own/GepSigned.lean`: the signed `getelementptr` and an owned array below a pointer

At a concrete state (`stArr`: one global block holding the `int`s `[3, 5, 7, 11]`, aligned to 4, and
`endPtr` one past its last element):
- **the pointer arithmetic**: `ptrBelow endPtr 16` is the block's start, `end[-1]` is element 3
  (`ptrAddZ_neg_eq`, and at Clang's index `0 - 1` by evaluation), the room below `endPtr` gives the
  step's guard (`RoomZ.of_below`); two steps in a row (`ptrAddZ_addZ`) and the guard of the second
  one (`RoomZ.addZ_of_room`), at any pointer;
- **the selectable lift**: `Spec.gep_sval64`, selected for a declaration, takes a step back through
  `lvcgen` (`gep_back`), its guard from the precondition; it applies at `stArr`;
- **the loads below a pointer**: `ltripleL_loadInt32G_negIdx` (`end[-1]`), `ltripleL_loadInt32G_below`
  (`end[-4]`, a signed index) and `ltripleL_loadInt32G_eq` (element 2 through a computed address)
  apply at `stArr`.
-/

namespace LLVM2Lean.Tests.IR.Own.GepSigned

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own FVM.Memory LLVM2Lean.IR.MemInst MProp

/-- The `int`s of the array. -/
def xs : List (BitVec 32) := [3, 5, 7, 11]

/-- One global block holding `xs`, aligned to 4. -/
def arrMem : Mem := globalsMem [GBlock.ints 32 xs 4]

/-- One past the array's last element. -/
def endPtr : Ptr := (gptr 0).add 16

/-- The state: `arrMem`, nothing active. -/
def stArr : St := { mem := arrMem }

section
variable {w : Who}

theorem arrMem_wf : arrMem.Wf := globalsMem_wf _ _

/-- The array starts `16` bytes below `endPtr`. -/
theorem below_endPtr : ptrBelow endPtr (xs.length * 4) = gptr 0 := by decide

/-- `end[-1]` is element 3 of the four below `endPtr` (`ptrAddZ_neg_eq`). -/
example : ptrAddZ endPtr (-((1 : Nat) : Int) * ((4 : Nat) : Int)) =
    (ptrBelow endPtr (4 * 4)).add ((4 - 1) * 4) :=
  ptrAddZ_neg_eq (by decide) (by decide)

/-- `end[-1]` at Clang's index `0 - 1` is element 3. -/
example : ptrAddZ endPtr ((0#64 - 1#64).toInt * ((4 : Nat) : Int)) = (gptr 0).add (3 * 4) := by
  decide

/-- One step back then one forward: `a[i][-1]` of a row of 3 `int`s is element `3 i - 1`
(`ptrAddZ_addZ`). -/
example (p : Ptr) (h : p.off.toNat + 12 < 2 ^ 64) : ptrAddZ (ptrAddZ p 12) (-4) = p.add 8 := by
  rw [ptrAddZ_addZ p 12 (-4) (by omega) (by omega)]
  exact ptrAddZ_eq_add p (by decide)

/-- A negative step stays inside an array of 4 `int`s from its second element
(`RoomZ.addZ_of_room`). -/
example {m : Mem} {p : Ptr} (h : Room m p 16) : RoomZ m (ptrAddZ p 4) (-4) :=
  RoomZ.addZ_of_room h (by decide) (by decide) (by decide) (by decide)

/-- The room of the array below `endPtr`. -/
theorem room_below : Room arrMem (ptrBelow endPtr (xs.length * 4)) (xs.length * 4) := by
  decide +kernel

/-- The array's stored bytes are its data bytes, owned in full. -/
theorem own_arr : own (ownArr (ptrBelow endPtr (xs.length * 4)) Perm.full (intBytes 32 xs)) arrMem :=
  own_ownArr_of_holds (by decide +kernel)

/-- They read as `xs`. -/
theorem arr_reads :
    ReadsInts 32 (globOf arrMem) (ptrBelow endPtr (xs.length * 4)) (intBytes 32 xs) xs :=
  readsInts_intBytes (by decide) _ _ _ (by decide)

/-- The read guards of the four `int`s, off `arrMem`. -/
theorem arr_ok : IntsOK arrMem 32 (ptrBelow endPtr (xs.length * 4)) 4 xs.length .read := by
  decide +kernel

/-- The step back to `end[-1]` has room (`RoomZ.of_below`, `k = 1 ≤ 4`). -/
theorem roomZ_back : RoomZ arrMem endPtr (-1 * ((4 : Nat) : Int)) :=
  RoomZ.of_below (n := 4) (sz := 4) room_below (by decide) (by decide)

/-! ## The selectable lift -/

attribute [-lspec_pres] Spec.gep_val64 in
attribute [local lspec_pres] Spec.gep_sval64 in
/-- **A step back through the walk**: `getelementptr inbounds [4 x i8], ptr %p, i64 -1` by the
signed lift, its guard (`RoomZ`) entailed from the precondition, the state facts kept. -/
theorem gep_back (p : Ptr) (F : LProp) :
    LTriple stL (gep { inbounds := true } (.arr 4 (.int 8)) (.val p) [⟨64, .val (0#64 - 1#64)⟩] 0)
      (fun _ s _ r => RoomZ s.mem p ((0#64 - 1#64).toInt * (Ty.arr 4 (Ty.int 8)).allocSize) ∧ F r)
      (fun v _ s _ r => v = .val (ptrAddZ p ((0#64 - 1#64).toInt * (Ty.arr 4 (Ty.int 8)).allocSize)) ∧
        RoomZ s.mem p ((0#64 - 1#64).toInt * (Ty.arr 4 (Ty.int 8)).allocSize) ∧ F r)
      (fun _ _ _ _ => False) DivPost.total := by
  lvcgen

/-- **The step back applies at `stArr`**, from `endPtr`. -/
theorem gep_back_applies : Applies (gep_back (w := w) endPtr emp) stArr :=
  fun _ _ => ⟨arrMem_wf, own_mono (fun _ h => ⟨by
    have e : (0#64 - 1#64).toInt * ((Ty.arr 4 (Ty.int 8)).allocSize : Int) =
        -1 * ((4 : Nat) : Int) := by decide
    rw [e]; exact roomZ_back, h⟩) (own_emp _)⟩

/-! ## The loads below a pointer -/

/-- The state facts of the tests: the guards off `arrMem` kept, the bytes read as `xs`. -/
abbrev ΦA (s : St) : Prop :=
  GuardsKept arrMem s.mem ∧ ReadsInts 32 (globOf s.mem) (ptrBelow endPtr (xs.length * 4))
    (intBytes 32 xs) xs

/-- **`end[-1]` at Clang's index applies at `stArr`** (`ltripleL_loadInt32G_negIdx`). -/
theorem loadInt32G_negIdx_applies :
    Applies (ltripleL_loadInt32G_negIdx (m₀ := arrMem) (e := endPtr) (π := Perm.full)
      (acc := .read) (bs := intBytes 32 xs) (xs := xs) ΦA (fun _ h => h.1) (fun _ h => h.2) 1#64
      emp (fun _ _ _ _ => False) DivPost.total (by decide) (by decide) rfl) stArr :=
  fun _ _ => ⟨arrMem_wf,
    own_mono (fun _ h => ⟨⟨.refl _, arr_reads⟩, arr_ok, by rw [sep_emp]; exact h⟩) own_arr⟩

/-- **`end[-4]`, a signed index, applies at `stArr`** (`ltripleL_loadInt32G_below`). -/
theorem loadInt32G_below_applies :
    Applies (ltripleL_loadInt32G_below (m₀ := arrMem) (e := endPtr) (π := Perm.full)
      (acc := .read) (bs := intBytes 32 xs) (xs := xs) ΦA (fun _ h => h.1) (fun _ h => h.2) (-4)
      emp (fun _ _ _ _ => False) DivPost.total (by decide) (by decide) rfl) stArr :=
  fun _ _ => ⟨arrMem_wf,
    own_mono (fun _ h => ⟨⟨.refl _, arr_reads⟩, arr_ok, by rw [sep_emp]; exact h⟩) own_arr⟩

/-- **Element 2 through a computed address applies at `stArr`** (`ltripleL_loadInt32G_eq`: two
signed steps from the start, `+12` then `-4`). -/
theorem loadInt32G_eq_applies :
    Applies (ltripleL_loadInt32G_eq (m₀ := arrMem) (q := ptrBelow endPtr (xs.length * 4))
      (π := Perm.full) (acc := .read) (bs := intBytes 32 xs) (xs := xs) ΦA (fun _ h => h.1)
      (fun _ h => h.2) (k := 2) (r := ptrAddZ (ptrAddZ (gptr 0) 12) (-4)) (by decide) emp
      (fun _ _ _ _ => False) DivPost.total (by decide) rfl) stArr :=
  fun _ _ => ⟨arrMem_wf,
    own_mono (fun _ h => ⟨⟨.refl _, arr_reads⟩, arr_ok, by rw [sep_emp]; exact h⟩) own_arr⟩

end

end LLVM2Lean.Tests.IR.Own.GepSigned
