; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2113 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'zeroext and signext' are incompatible!

declare void @f(i32 zeroext signext)
define i32 @main() {
entry:
  ret i32 0
}
