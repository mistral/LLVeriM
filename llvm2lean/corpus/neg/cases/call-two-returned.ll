; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3988 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: More than one parameter has attribute returned!

declare i32 @f(i32, i32)
define i32 @main() {
entry:
  %r = call i32 @f(i32 returned 1, i32 returned 2)
  ret i32 0
}
