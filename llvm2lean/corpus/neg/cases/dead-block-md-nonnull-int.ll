; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: nonnull applies only to pointer types

define i32 @main() {
entry:
  ret i32 0
dead:
  %p = alloca i32
  %v = load i32, ptr %p, !nonnull !0
  ret i32 %v
}
!0 = !{}
