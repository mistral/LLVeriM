; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3063,
; LLParser.cpp:7170 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: 'builtin' attribute not valid on function

declare void @f() builtin
define i32 @main() {
entry:
  ret i32 0
}
