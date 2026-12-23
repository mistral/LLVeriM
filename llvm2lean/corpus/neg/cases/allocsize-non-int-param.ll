; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2438 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: argument must refer to an integer parameter

declare ptr @f(ptr) allocsize(0)
define i32 @main() {
entry:
  ret i32 0
}
