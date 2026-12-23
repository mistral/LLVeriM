import LLVM2Lean.Tests.Bench.B2.ArrMaxDouble
import LLVM2Lean.IR.Own.Concrete

/-!
# `arr_max_double` and owned 64-bit arrays: the contracts apply at concrete states

At concrete states with a well-formed memory (`Applies`, `concrete_applies`), each a global block
of `double`s aligned to 8:
- **the 64-bit loads** (`IR/Own/StoredInts.lean`) over the stored bytes of `[1.0, 2.5, 0.5]`,
  with the guards off a snapshot: element 1 (`ltripleL_loadInt64G_ownArr`) and element 0 at the
  array's own pointer (`ltripleL_loadInt64G_ownArr_base`);
- **`arr_max_double_call_bytes`** there, and the re-derived originals `arr_max_double_rel` and
  `arr_max_double_spec`, which return the bits of `2.5`;
- **a NaN first element** (`[NaN, 1.0]`): `arr_max_double_rel` returns that NaN's bits, as
  `fpmax_nan_head` says (`fcmp ogt` with a NaN operand is false).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.ArrMaxDoubleTests

open BenchProofs.B2.ArrMaxDouble MProp

/-- The array: the bits of `[1.0, 2.5, 0.5]`. -/
def xs : List (BitVec 64) := [0x3FF0000000000000, 0x4004000000000000, 0x3FE0000000000000]

/-- The memory: one global block, aligned to 8, holding `xs`. -/
def arrMem : Mem := globalsMem [.ints 64 xs 8]

/-- The array's pointer: the block's start. -/
def a : Ptr := gptr 0

/-- The caller state: the memory holding the array, nothing active. -/
def s₁ : St := { mem := arrMem }

/-- The bytes stored there, as `storedBytes` reads them. -/
def bs : List Byte := storedBytes arrMem a (xs.length * 8)

/-- An array whose first element is a NaN: the bits of `[NaN, 1.0]`. -/
def ns : List (BitVec 64) := [0x7FF8000000000000, 0x3FF0000000000000]

/-- The memory holding `ns`. -/
def nanMem : Mem := globalsMem [.ints 64 ns 8]

/-- The caller state over `nanMem`. -/
def sN : St := { mem := nanMem }

section
variable {w : Who}

theorem wf_arrMem : arrMem.Wf := globalsMem_wf _ _

theorem arrMem_intArr : IntArr arrMem 64 8 8 a xs := by decide +kernel

/-- The stored bytes read as `xs` (from the array as loads see it). -/
theorem arrMem_reads : ReadsInts 64 (globOf arrMem) a bs xs :=
  readsInts64_of_intArr arrMem_intArr (by decide) (by decide +kernel)

/-- The stored bytes owned in full. -/
theorem own_arr : own (ownArr a Perm.full bs) arrMem :=
  (own_storedInts_of_intArr (wd := 64) (by decide) arrMem_intArr (by decide)
    (by decide +kernel)).1

-- the stored bytes' reading at `arrMem`, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact arrMem_reads)

/-- The maximum is `2.5`, bit for bit. -/
theorem fpmax_xs : fpmax xs (xs.length - 1) = 0x4004000000000000 := by decide +kernel

/-- With a NaN first element, the result is that NaN. -/
theorem fpmax_ns : fpmax ns (ns.length - 1) = 0x7FF8000000000000 := by decide +kernel

/-! ## The loads -/

/-- What the loads take of the state: the guards of `arrMem`, the bytes read as `xs`. -/
def ΦD (s : St) : Prop :=
  GuardsKept arrMem s.mem ∧ ReadsInts 64 (globOf s.mem) a bs xs

/-- **The guarded load of element 1 applies at `s₁`** (`ltripleL_loadInt64G_ownArr`). -/
theorem loadInt64G_ownArr_applies :
    Applies (ltripleL_loadInt64G_ownArr (q := a) (π := Perm.full) (acc := .read) (bs := bs)
      (xs := xs) ΦD (fun _ h => h.1) (fun _ h => h.2) 1 MProp.emp (fun _ _ _ _ => False)
      DivPost.total (by decide) rfl) s₁ :=
  fun _ _ => ⟨wf_arrMem,
    own_mono (fun _ h => ⟨⟨.refl _, arrMem_reads⟩, by decide +kernel, by rw [sep_emp]; exact h⟩)
      own_arr⟩

/-- **The guarded load of element 0 at the array's own pointer applies at `s₁`**
(`ltripleL_loadInt64G_ownArr_base`). -/
theorem loadInt64G_ownArr_base_applies :
    Applies (ltripleL_loadInt64G_ownArr_base (q := a) (π := Perm.full) (acc := .read)
      (bs := bs) (xs := xs) ΦD (fun _ h => h.1) (fun _ h => h.2) MProp.emp (fun _ _ _ _ => False)
      DivPost.total (by decide) rfl) s₁ :=
  fun _ _ => ⟨wf_arrMem,
    own_mono (fun _ h => ⟨⟨.refl _, arrMem_reads⟩, by decide +kernel, by rw [sep_emp]; exact h⟩)
      own_arr⟩

/-! ## `arr_max_double` -/

/-- **`arr_max_double_call_bytes` applies at `s₁`**: the array's bytes owned with the read guards
of its 8-byte elements off `arrMem`, read as the bits of `[1.0, 2.5, 0.5]`. -/
theorem arr_max_double_call_bytes_applies :
    Applies (arr_max_double_call_bytes (w := w) maxMod 0 maxMod.get_f0 a Perm.full bs xs 3#32
      (by decide) (by decide) (by decide) [] arrMem s₁) s₁ := by
  concrete_applies

/-- The re-derived `arr_max_double_rel` at `s₁`: the bits of `2.5`, the array unchanged. -/
example :
    wp (Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32)], [], {}⟩ : M Ret)
      (Post s₁ a xs) ET Orc.zero s₁ [] :=
  (arr_max_double_rel a xs 3#32 (by decide) (by decide) (by decide) [] s₁).le_wp Orc.zero s₁ []
    ⟨rfl, List.not_mem_nil,
      .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false, arrMem_intArr,
      wf_arrMem, by decide +kernel⟩

/-- The re-derived `arr_max_double_spec` at `s₁`. -/
example :
    wp (Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 64 (.val (fpmax xs (xs.length - 1)))) ∧
        IntArr s.mem 64 8 8 a xs ∧ St.KeptR s₁ s) ET Orc.zero s₁ [] :=
  (arr_max_double_spec a rfl xs 3#32 (by decide) (by decide) (by decide) [] s₁).le_wp Orc.zero s₁
    [] ⟨rfl, List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, arrMem_intArr,
      wf_arrMem, by decide +kernel⟩

/-- The re-derived `arr_max_double_rel` with a NaN first element: that NaN's bits. -/
example :
    wp (Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 64 (.val 0x7FF8000000000000)) ∧ St.KeptR sN s) ET
      Orc.zero sN [] :=
  wp_mono (fun _ _ _ _ ⟨hr, _, hk⟩ => ⟨fpmax_ns ▸ hr, hk⟩) (fun _ _ _ h => h)
    ((arr_max_double_rel a ns 2#32 (by decide) (by decide) (by decide) [] sN).le_wp Orc.zero sN []
      ⟨rfl, List.not_mem_nil,
        .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
        by decide +kernel, globalsMem_wf _ _, by decide +kernel⟩)

end

end BenchProofs.B2.ArrMaxDoubleTests
