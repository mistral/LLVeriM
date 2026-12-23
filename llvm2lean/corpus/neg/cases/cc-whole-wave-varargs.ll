; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3136 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Calling convention does not support varargs or perfect forwarding!

declare amdgpu_gfx_whole_wave void @f(i1, ...)
define i32 @main() {
entry:
  ret i32 0
}
