; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3853 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: calling convention does not permit calls

define amdgpu_kernel void @k() {
entry:
  ret void
}
define i32 @main() {
entry:
  call amdgpu_kernel void @k()
  ret i32 0
}
