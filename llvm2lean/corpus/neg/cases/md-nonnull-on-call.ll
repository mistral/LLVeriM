; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:5829 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: nonnull applies only to load instructions, use attributes for calls or invokes

define ptr @f() {
entry:
  ret ptr null
}
define i32 @main() {
entry:
  %p = call ptr @f(), !nonnull !0
  %c = icmp eq ptr %p, null
  %r = zext i1 %c to i32
  ret i32 %r
}
!0 = !{}
