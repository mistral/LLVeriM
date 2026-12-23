import LLVM2Lean.Tests.Bench.B2.BinSearchO2
import LLVM2Lean.IR.Own.Concrete

/-!
# `bin_search`'s native contracts apply: their preconditions at concrete states

A local triple whose precondition no state meets says nothing. Each contract of
`LLVM2Lean/Tests/Bench/B2/BinSearch.lean` (`-O1`) and `BinSearchO2.lean` (`-O2`) is shown here to apply at a
concrete state with a well-formed memory (`Applies`, `concrete_applies`): one writable global
block, aligned to 4, holding the sorted `i32` array `[5, 7]` (`arrMem`), nothing active.

* **Over stored bytes**: `bin_search_call_bytes` and `bin_search_O2_call_bytes`, the bytes owned in
  full with their read guards off `arrMem` (`ownStoredG`), read as `[5, 7]` (`ReadsInts`).
* **The empty array at the null pointer**: `bin_search_call_nil` and `bin_search_O2_call_nil`.
* **The re-derived originals** at the same state, `Mem.Wf` included: `bin_search_rel` and
  `bin_search_O2_rel` (keys `5` and `7`), `bin_search_spec` and `bin_search_O2_spec` (keys `8` and
  `6`, not in the array).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
open BenchProofs.B2.BinSearch (Sorted BSRes Post PostK)

namespace BenchProofs.B2.BinSearchApplies

export FVM.Memory (Applies)

/-- The array: sorted, two elements. -/
def xs : List (BitVec 32) := [5, 7]

/-- The memory: one writable global block, aligned to 4, holding `xs`. -/
def arrMem : Mem := globalsMem [.ints 32 xs 4]

/-- The array's pointer: the block's start. -/
def a : Ptr := gptr 0

/-- The state: the memory holding the array, every other field at its start value (no active
function, no activation, no root made). -/
def s₁ : St := { mem := arrMem }

theorem sorted : Sorted xs := by
  intro i j hi hj hij
  simp only [xs, List.length_cons, List.length_nil] at hi hj
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> first | omega | decide +revert

section
variable {w : Who}

theorem wf_arrMem : arrMem.Wf := globalsMem_wf _ _

theorem intArr : IntArr arrMem 32 4 4 a xs := by decide +kernel

/-- The array's bytes read as `xs`, decided on the memory. -/
theorem reads : ReadsInts 32 (globOf arrMem) a (intBytes 32 xs) xs :=
  readsInts_intBytes (by decide) _ _ _ (by decide +kernel)

-- the array's reading at `arrMem`, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact reads)

/-! ## `-O1` -/

/-- **`bin_search_call_bytes` applies at `s₁`**: the array's data bytes owned with their read guards
off `arrMem`, read as `[5, 7]`, the caller (no activation) letting the reads pass. -/
theorem bin_search_call_bytes_applies :
    Applies (BinSearch.bin_search_call_bytes (w := w) BinSearch.bsMod 0 BinSearch.bsMod.get_f0 a
      Perm.full (intBytes 32 xs) xs 2#32 7#32 rfl (by decide) sorted [] arrMem s₁) s₁ := by
  concrete_applies

/-- **`bin_search_call_nil` applies at the null pointer.** -/
theorem bin_search_call_nil_applies :
    Applies (BinSearch.bin_search_call_nil (w := w) BinSearch.bsMod 0 BinSearch.bsMod.get_f0
      Ptr.null [] rfl 0#32 7#32 rfl [] s₁) s₁ := by
  concrete_applies

/-- The re-derived `bin_search_rel` at `s₁`: `5` is found. -/
example :
    wp (Module.call {} BinSearch.bsMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 2#32), .int 32 (.val 5#32)], [], {}⟩ : M Ret)
      (PostK s₁ xs 5#32) ET Orc.zero s₁ [] :=
  (BinSearch.bin_search_rel a xs 2#32 5#32 rfl (by decide) sorted [] s₁).le_wp Orc.zero s₁ []
    ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl
      false, intArr, wf_arrMem, by decide +kernel⟩

/-- The re-derived `bin_search_spec` at `s₁`: `8` is missed, the array is kept. -/
example :
    wp (Module.call {} BinSearch.bsMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 2#32), .int 32 (.val 8#32)], [], {}⟩ : M Ret)
      (Post a xs 8#32) ET Orc.zero s₁ [] :=
  (BinSearch.bin_search_spec a rfl xs 2#32 8#32 rfl (by decide) sorted []).le_wp Orc.zero s₁ []
    ⟨List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, intArr, wf_arrMem, by decide +kernel⟩

/-! ## `-O2` -/

/-- **`bin_search_O2_call_bytes` applies at `s₁`**: the array's data bytes owned with their read
guards off `arrMem`, read as `[5, 7]`, the caller (no activation) letting the reads pass. -/
theorem bin_search_O2_call_bytes_applies :
    Applies (BinSearchO2.bin_search_O2_call_bytes (w := w) BinSearchO2.bsMod 0
      BinSearchO2.bsMod.get_f0 a Perm.full (intBytes 32 xs) xs 2#32 7#32 rfl (by decide) sorted
      [] arrMem s₁) s₁ := by
  concrete_applies

/-- **`bin_search_O2_call_nil` applies at the null pointer.** -/
theorem bin_search_O2_call_nil_applies :
    Applies (BinSearchO2.bin_search_O2_call_nil (w := w) BinSearchO2.bsMod 0
      BinSearchO2.bsMod.get_f0 Ptr.null [] rfl 0#32 7#32 rfl [] s₁) s₁ := by
  concrete_applies

/-- The re-derived `bin_search_O2_rel` at `s₁`: `7` is found. -/
example :
    wp (Module.call {} BinSearchO2.bsMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 2#32), .int 32 (.val 7#32)], [], {}⟩ : M Ret)
      (PostK s₁ xs 7#32) ET Orc.zero s₁ [] :=
  (BinSearchO2.bin_search_O2_rel a xs 2#32 7#32 rfl (by decide) sorted [] s₁).le_wp Orc.zero s₁ []
    ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl
      false, intArr, wf_arrMem, by decide +kernel⟩

/-- The re-derived `bin_search_O2_spec` at `s₁`: `6` is missed, the array is kept. -/
example :
    wp (Module.call {} BinSearchO2.bsMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 2#32), .int 32 (.val 6#32)], [], {}⟩ : M Ret)
      (Post a xs 6#32) ET Orc.zero s₁ [] :=
  (BinSearchO2.bin_search_O2_spec a rfl xs 2#32 6#32 rfl (by decide) sorted []).le_wp Orc.zero s₁
    [] ⟨List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, intArr, wf_arrMem, by decide +kernel⟩

end

end BenchProofs.B2.BinSearchApplies
