import LLVM2Lean.Tests.Bench.B2.ArrMax
import LLVM2Lean.IR.Own.Concrete

/-!
# `arr_max` and the integer intrinsics: the contracts apply at concrete states

- **The intrinsics' lifts** (`IR/Own/IntOps.lean`): a function per intrinsic, each calling it once
  and returning its result, walked by `llvm_lvcgen` over owned memory (`smax_body`, …): `smax`,
  `smin`, `umax`, `umin` give the value on defined operands, `abs` the magnitude off `INT_MIN` and
  poison at `INT_MIN` under `is_int_min_poison` (`abs_body_intMin`), as LangRef has it. Each body's
  precondition holds at a call's entry (`Applies`).
- **`arr_max`** at a concrete state with a well-formed memory (`Applies`, `concrete_applies`): one
  global block holding the `int`s `[3, -5, 7]`. `arr_max_call_bytes` applies there, and the
  re-derived originals `arr_max_rel` and `arr_max_spec` return `7`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.ArrMaxTests

open BenchProofs.B2.ArrMax MProp

/-! ## The intrinsics -/

ll_def intOpsMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @f_smax(i32 %a, i32 %b) {
entry:
  %r = call i32 @llvm.smax.i32(i32 %a, i32 %b)
  ret i32 %r
}

define i32 @f_smin(i32 %a, i32 %b) {
entry:
  %r = call i32 @llvm.smin.i32(i32 %a, i32 %b)
  ret i32 %r
}

define i32 @f_umax(i32 %a, i32 %b) {
entry:
  %r = call i32 @llvm.umax.i32(i32 %a, i32 %b)
  ret i32 %r
}

define i32 @f_umin(i32 %a, i32 %b) {
entry:
  %r = call i32 @llvm.umin.i32(i32 %a, i32 %b)
  ret i32 %r
}

define i32 @f_abs(i32 %a) {
entry:
  %r = call i32 @llvm.abs.i32(i32 %a, i1 true)
  ret i32 %r
}

declare i32 @llvm.smax.i32(i32, i32)
declare i32 @llvm.smin.i32(i32, i32)
declare i32 @llvm.umax.i32(i32, i32)
declare i32 @llvm.umin.i32(i32, i32)
declare i32 @llvm.abs.i32(i32, i1)
"

section
variable {w : Who}

/-- **`llvm.smax.i32`** in a walk: the larger operand as signed. -/
theorem smax_body (a b : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} intOpsMod call 0 intOpsMod.f0)
        (0, #[.int 32 (.val a), .int 32 (.val b)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (if a.sle b then b else a))) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen

/-- **`llvm.smin.i32`** in a walk: the smaller operand as signed. -/
theorem smin_body (a b : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} intOpsMod call 1 intOpsMod.f1)
        (0, #[.int 32 (.val a), .int 32 (.val b)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (if a.sle b then a else b))) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen

/-- **`llvm.umax.i32`** in a walk: the larger operand as unsigned. -/
theorem umax_body (a b : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} intOpsMod call 2 intOpsMod.f2)
        (0, #[.int 32 (.val a), .int 32 (.val b)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (if a.ule b then b else a))) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen

/-- **`llvm.umin.i32`** in a walk: the smaller operand as unsigned. -/
theorem umin_body (a b : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} intOpsMod call 3 intOpsMod.f3)
        (0, #[.int 32 (.val a), .int 32 (.val b)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (if a.ule b then a else b))) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen

/-- **`llvm.abs.i32` with `is_int_min_poison`** in a walk, off `INT_MIN`: the magnitude. -/
theorem abs_body (a : BitVec 32) (ha : a ≠ BitVec.intMin 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} intOpsMod call 4 intOpsMod.f4) (0, #[.int 32 (.val a)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val a.abs)) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hb : (a == BitVec.intMin 32) = false := by simpa using ha
  refine LTriple.runBM_one ?_
  llvm_lvcgen [hb]

/-- **`llvm.abs.i32` with `is_int_min_poison` at `INT_MIN`**: poison, as LangRef has it; the walk
does not define it away. -/
theorem abs_body_intMin (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} intOpsMod call 4 intOpsMod.f4)
        (0, #[.int 32 (.val (BitVec.intMin 32))]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun v _ _ _ r => v = .ret (.int 32 .poison) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen

/-- The state at a call's entry: one frame pushed on the empty memory. -/
abbrev sEntry : St := { mem := Mem.empty.pushFrame }

theorem top_entry : TopFrameEmpty sEntry.mem := ⟨_, _, rfl, rfl⟩

/-- `smax_body` applies at a call's entry. -/
theorem smax_body_applies (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (smax_body (w := w) a b call) sEntry :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨top_entry, h⟩) (own_emp _)⟩

/-- `smin_body` applies at a call's entry. -/
theorem smin_body_applies (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (smin_body (w := w) a b call) sEntry :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨top_entry, h⟩) (own_emp _)⟩

/-- `umax_body` applies at a call's entry. -/
theorem umax_body_applies (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (umax_body (w := w) a b call) sEntry :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨top_entry, h⟩) (own_emp _)⟩

/-- `umin_body` applies at a call's entry. -/
theorem umin_body_applies (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (umin_body (w := w) a b call) sEntry :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨top_entry, h⟩) (own_emp _)⟩

/-- `abs_body` applies at a call's entry, at `-5`. -/
theorem abs_body_applies (call : CallTarget → M Ret) :
    Applies (abs_body (w := w) (-5#32) (by decide) call) sEntry :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨top_entry, h⟩) (own_emp _)⟩

/-- `abs_body_intMin` applies at a call's entry. -/
theorem abs_body_intMin_applies (call : CallTarget → M Ret) :
    Applies (abs_body_intMin (w := w) call) sEntry :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨top_entry, h⟩) (own_emp _)⟩

end

/-! ## `arr_max` -/

/-- The array: `[3, -5, 7]`. -/
def xs : List (BitVec 32) := [3, -5#32, 7]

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

/-- The stored bytes read as `xs` (from the array as loads see it). -/
theorem arrMem_reads : ReadsInts 32 (globOf arrMem) a bs xs :=
  readsInts32_of_intArr arrMem_intArr (by decide) (by decide +kernel)

-- the stored bytes' reading at `arrMem`, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact arrMem_reads)

/-- The maximum is `7`. -/
theorem pmax_xs : pmax xs (xs.length - 1) = 7 := by decide

/-- **`arr_max_call_bytes` applies at `s₁`**: the array's bytes owned with their read guards off
`arrMem`, read as `[3, -5, 7]`. -/
theorem arr_max_call_bytes_applies :
    Applies (arr_max_call_bytes (w := w) maxMod 0 maxMod.get_f0 a Perm.full bs xs 3#32
      (by decide) (by decide) (by decide) [] arrMem s₁) s₁ := by
  concrete_applies

/-- The re-derived `arr_max_rel` at `s₁`: `arr_max` returns `7`, the array unchanged. -/
example :
    wp (Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32)], [], {}⟩ : M Ret)
      (Post s₁ a xs) ET Orc.zero s₁ [] :=
  (arr_max_rel a xs 3#32 (by decide) (by decide) (by decide) [] s₁).le_wp Orc.zero s₁ []
    ⟨rfl, List.not_mem_nil,
      .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false, arrMem_intArr,
      wf_arrMem, by decide +kernel⟩

/-- The re-derived `arr_max_spec` at `s₁`. -/
example :
    wp (Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val 3#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (pmax xs (xs.length - 1)))) ∧
        IntArr s.mem 32 4 4 a xs ∧ St.KeptR s₁ s) ET Orc.zero s₁ [] :=
  (arr_max_spec a rfl xs 3#32 (by decide) (by decide) (by decide) [] s₁).le_wp Orc.zero s₁ []
    ⟨rfl, List.not_mem_nil, ⟨rfl, StG.IdsBelow.of_acts_nil rfl Nat.one_pos, rfl⟩, arrMem_intArr,
      wf_arrMem, by decide +kernel⟩

end

end BenchProofs.B2.ArrMaxTests
