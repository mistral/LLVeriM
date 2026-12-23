; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:5837 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: noundef applies only to load instructions

define i32 @f() {
entry:
  ret i32 poison
}
define i32 @main() {
entry:
  %v = call i32 @f(), !noundef !0
  ret i32 0
}
!0 = !{}
