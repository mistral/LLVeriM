; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:3281 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: pointer to this type is invalid

declare void @f(metadata*)
define i32 @main() {
entry:
  ret i32 0
}
