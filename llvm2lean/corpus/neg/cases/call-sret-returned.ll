; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2107 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'sret and returned' are incompatible!

define ptr @g(ptr %fp, ptr %p) {
entry:
  %r = call ptr %fp(ptr sret(i32) returned %p)
  ret ptr %r
}
define i32 @main() {
entry:
  ret i32 0
}
