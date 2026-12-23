; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2295 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: immarg attribute only applies to intrinsics

declare void @f(i32 immarg)
define i32 @main() {
entry:
  ret i32 0
}
