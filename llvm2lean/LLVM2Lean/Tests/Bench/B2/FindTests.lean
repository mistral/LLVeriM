import LLVM2Lean.Tests.Bench.B2.Find
import LLVM2Lean.IR.Own.Concrete

/-!
# `find`: the contracts apply at concrete states

At a concrete state with a well-formed memory (`Applies`, `concrete_applies`): one global block
holding the `int`s `[4, 9, 4]`.
- `find_call_bytes` applies there, and the re-derived originals give `1` for the key `9`
  (`find_rel`, `find_kept`, `find_spec`) and `-1` for a key not in the array;
- **the empty array**: `find_call_nil` applies at the null pointer, and `find_rel` returns `-1` on
  an empty array at the block's start (`IntArr` asks a pointer to a block, so the null pointer is
  not one).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.FindTests

open BenchProofs.B2.Find MProp

/-- The array: `[4, 9, 4]`. -/
def xs : List (BitVec 32) := [4, 9, 4]

/-- The memory: one global block, aligned to 4, holding `xs`. -/
def arrMem : Mem := globalsMem [.ints 32 xs 4]

/-- The array's pointer: the block's start. -/
def a : Ptr := gptr 0

/-- The caller state: the memory holding the array, nothing active. -/
def s₁ : St := { mem := arrMem }

/-- The bytes stored there, as `storedBytes` reads them. -/
def bs : List Byte := storedBytes arrMem a (xs.length * 4)

section
variable {w : Who}

theorem wf_arrMem : arrMem.Wf := globalsMem_wf _ _

theorem arrMem_intArr : IntArr arrMem 32 4 4 a xs := by decide +kernel

/-- The empty array at the block's start, as loads see it. -/
theorem arrMem_intArr_nil : IntArr arrMem 32 4 4 a [] := by decide +kernel

/-- The stored bytes read as `xs` (from the array as loads see it). -/
theorem arrMem_reads : ReadsInts 32 (globOf arrMem) a bs xs :=
  readsInts32_of_intArr arrMem_intArr (by decide) (by decide +kernel)

-- the stored bytes' reading at `arrMem`, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact arrMem_reads)

/-- The first `9` is at index `1`; there is no `5`. -/
theorem res_xs : res xs 9 = 1 ∧ res xs 5 = -1#32 := by decide

/-- **`find_call_bytes` applies at `s₁`**: the array's bytes owned with their read guards off
`arrMem`, read as `[4, 9, 4]`. -/
theorem find_call_bytes_applies :
    Applies (find_call_bytes (w := w) findMod 0 findMod.get_f0 a Perm.full bs xs 3#32 9#32
      (by decide) (by decide) [] arrMem s₁) s₁ := by
  concrete_applies

/-- **`find_call_nil` applies at the null pointer**: no element is read, nothing owned. -/
theorem find_call_nil_applies :
    Applies (find_call_nil (w := w) findMod 0 findMod.get_f0 Ptr.null [] rfl 0#32 9#32 rfl []
      s₁) s₁ := by
  concrete_applies

/-- The precondition of `find_rel` at `s₁`, the array `ys` at `a`. -/
theorem pre_rel (ys : List (BitVec 32)) (h : IntArr arrMem 32 4 4 a ys)
    (hf : NoArgFrag (storedBytes arrMem a (ys.length * 4))) :
    s₁ = s₁ ∧ 0 ∉ s₁.active ∧ s₁.CallerPasses a false ∧ IntArr s₁.mem 32 4 4 a ys ∧ s₁.mem.Wf ∧
      NoArgFrag (storedBytes s₁.mem a (ys.length * 4)) :=
  ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
    h, wf_arrMem, hf⟩

/-- The re-derived `find_rel` at `s₁`: `find(a, 3, 9)` returns `1`. -/
example :
    wp (Module.call {} findMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32), .int 32 (.val 9#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (res xs 9#32))) ∧ St.KeptR s₁ s) ET Orc.zero s₁ [] :=
  (find_rel a xs 3#32 9#32 (by decide) (by decide) [] s₁).le_wp Orc.zero s₁ []
    (pre_rel xs arrMem_intArr (by decide +kernel))

/-- The re-derived `find_rel` on the empty array at `a`: `find(a, 0, 9)` returns `-1`. -/
example :
    wp (Module.call {} findMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val 9#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (res [] 9#32))) ∧ St.KeptR s₁ s) ET Orc.zero s₁ [] :=
  (find_rel a [] 0#32 9#32 rfl (by decide) [] s₁).le_wp Orc.zero s₁ []
    (pre_rel [] arrMem_intArr_nil (by decide))

/-- The re-derived `find_kept` at `s₁`. -/
example :
    wp (Module.call {} findMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32), .int 32 (.val 5#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (res xs 5#32))) ∧ St.KeptR s₁ s) ET Orc.zero s₁ [] :=
  (find_kept a rfl xs 3#32 5#32 (by decide) (by decide) [] s₁).le_wp Orc.zero s₁ []
    ⟨rfl, List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, arrMem_intArr,
      wf_arrMem, by decide +kernel⟩

/-- The re-derived `find_spec` at `s₁`: the result, the array kept. -/
example :
    wp (Module.call {} findMod
        ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32), .int 32 (.val 9#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (res xs 9#32))) ∧ IntArr s.mem 32 4 4 a xs) ET
      Orc.zero s₁ [] :=
  (find_spec a rfl xs 3#32 9#32 (by decide) (by decide) []).le_wp Orc.zero s₁ []
    ⟨List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, arrMem_intArr, wf_arrMem, by decide +kernel⟩

end

end BenchProofs.B2.FindTests
