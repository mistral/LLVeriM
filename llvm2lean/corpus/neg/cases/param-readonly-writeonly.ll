; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2131 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'readonly and writeonly' are incompatible!

declare void @f(ptr readonly writeonly)
define i32 @main() {
entry:
  ret i32 0
}
