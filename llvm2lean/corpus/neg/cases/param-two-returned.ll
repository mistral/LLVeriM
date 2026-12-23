; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2313 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: More than one parameter has attribute returned!

declare i32 @f(i32 returned, i32 returned)
define i32 @main() {
entry:
  ret i32 0
}
