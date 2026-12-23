; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:651 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Only global arrays can have appending linkage!

@g = appending global i32 7
define i32 @main() {
entry:
  ret i32 0
}
