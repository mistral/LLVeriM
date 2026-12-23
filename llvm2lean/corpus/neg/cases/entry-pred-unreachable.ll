; Hand-written negative case (scripts/neg): the entry block has a predecessor, an unreachable block.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Entry block to function must not have predecessors!

define i32 @main() {
entry:
  ret i32 0
dead:
  br label %entry
}
