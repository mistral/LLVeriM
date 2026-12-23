; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: not enough parameters specified for call

declare void @f(i32)
define i32 @main() {
entry:
  ret i32 0
dead:
  call void (i32) @f()
  ret i32 0
}
