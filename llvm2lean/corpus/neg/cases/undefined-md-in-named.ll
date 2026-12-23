; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:338 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: use of undefined metadata

!llvm.foo = !{!5}
define i32 @main() {
entry:
  ret i32 0
}
