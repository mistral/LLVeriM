; Hand-written negative case (scripts/neg): a phi with two entries for one predecessor (both edges
; of a conditional branch go to the same block) carrying different values. Reduced from
; Verifier/AmbiguousPhi.ll with a `main`, so that an acceptance shows which value we pick.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: PHI node has multiple entries for the same basic block with different incoming values!

define i32 @main() {
  br i1 false, label %a, label %a
a:
  %x = phi i32 [ 1, %0 ], [ 2, %0 ]
  ret i32 %x
}
