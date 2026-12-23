; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3927 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: immarg may not apply only to call sites

declare void @f(i32)
define i32 @main() {
entry:
  call void @f(i32 immarg 1)
  ret i32 0
}
