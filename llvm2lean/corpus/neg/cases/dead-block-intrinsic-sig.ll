; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Intrinsic called with incompatible signature

declare i32 @llvm.umax.i32(i32, i32)
define i32 @main() {
entry:
  ret i32 0
dead:
  %r = call i32 @llvm.umax.i32(i32 1)
  ret i32 %r
}
