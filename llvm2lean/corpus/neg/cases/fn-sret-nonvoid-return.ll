; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3042,
; LLParser.cpp:7193 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: functions with 'sret' argument must return void

declare i32 @f(ptr sret(i32))
define i32 @main() {
entry:
  ret i32 0
}
