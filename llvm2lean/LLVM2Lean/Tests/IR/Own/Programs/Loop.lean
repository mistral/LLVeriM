import LLVM2Lean.Frontend.LLDef

/-!
# The summation loop: program and arithmetic

`sum n = 0 + 1 + … + (n - 1)` (mod 2³²), a loop with block parameters, and the arithmetic its
proofs share: `sumTo`, the header's invariant `Inv` and its step. The body-mode test
(`LLVM2Lean/Tests/IR/Own/Body/Loop.lean`) and the whole-program run (`LLVM2Lean/Tests/IR/Logic/Run.lean`) prove the
same program. The names are in the namespace `LLVM2Lean.Tests.IR.Logic.Loop`.
-/

namespace LLVM2Lean.Tests.IR.Logic.Loop
open FVM

ll_def sumMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @sum(i32 noundef %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %body ]
  %s = phi i32 [ 0, %entry ], [ %s1, %body ]
  %c = icmp ult i32 %i, %n
  br i1 %c, label %body, label %done
body:
  %s1 = add i32 %s, %i
  %i1 = add i32 %i, 1
  br label %loop
done:
  ret i32 %s
}"

/-- `0 + 1 + … + (i - 1)`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo k + k

/-- The loop invariant at the header: `i ≤ n`, `s = sumTo i` (mod 2³²). -/
def Inv (n i s : BitVec 32) : Prop := i.toNat ≤ n.toNat ∧ s = BitVec.ofNat 32 (sumTo i.toNat)

/-- One step of the sum: `sumTo (i + 1) = sumTo i + i`, in `i32`. -/
theorem step (n i s : BitVec 32) (hinv : Inv n i s) (hlt : i.toNat < n.toNat) :
    Inv n (i + 1) (s + i) := by
  obtain ⟨_, rfl⟩ := hinv
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add]; have := n.isLt; simp; omega
  refine ⟨by omega, ?_⟩
  rw [h1, sumTo, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end LLVM2Lean.Tests.IR.Logic.Loop
