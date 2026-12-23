; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3089 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Calling convention requires void return type

declare amdgpu_kernel i32 @f()
define i32 @main() {
entry:
  ret i32 0
}
