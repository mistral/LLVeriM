; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3134 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Calling convention requires first argument to not be inreg

declare amdgpu_gfx_whole_wave void @f(i1 inreg)
define i32 @main() {
entry:
  ret i32 0
}
