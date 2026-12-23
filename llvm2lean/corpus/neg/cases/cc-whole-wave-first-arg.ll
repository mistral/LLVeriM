; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3132 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Calling convention requires first argument to be i1

declare amdgpu_gfx_whole_wave void @f(i32)
define i32 @main() {
entry:
  ret i32 0
}
