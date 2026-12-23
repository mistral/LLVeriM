; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2359 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'noinline and alwaysinline' are incompatible!

declare void @f() noinline alwaysinline
define i32 @main() {
entry:
  ret i32 0
}
