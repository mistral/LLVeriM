; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3102 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Calling convention disallows byval

declare amdgpu_cs void @f(ptr byval(i32))
define i32 @main() {
entry:
  ret i32 0
}
