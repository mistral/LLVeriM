; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: PHI nodes not grouped at top of basic block!

define i32 @main() {
entry:
  ret i32 0
d1:
  br label %d2
d2:
  %a = add i32 1, 2
  %p = phi i32 [ 1, %d1 ]
  ret i32 0
}
