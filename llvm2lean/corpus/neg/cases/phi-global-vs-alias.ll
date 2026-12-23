; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: PHI node has multiple entries for the same basic block with different incoming values!

@g = global [4 x i32] zeroinitializer
@al = alias [4 x i32], ptr @g
define i32 @main() {
entry:
  %x = add i32 0, 0
  switch i32 %x, label %b [ i32 1, label %b ]
b:
  %p = phi ptr [ @g, %entry ], [ @al, %entry ]
  ret i32 0
}
