; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:5864 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: align applies only to load instructions, use attributes for calls or invokes

define ptr @f() {
entry:
  ret ptr inttoptr (i64 1 to ptr)
}
define i32 @main() {
entry:
  %p = call ptr @f(), !align !0
  ret i32 0
}
!0 = !{i64 8}
