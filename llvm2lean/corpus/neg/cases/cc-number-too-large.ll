; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:1976 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: expected 32-bit integer (too large)

declare cc 4294967296 void @f()
define i32 @main() {
entry:
  ret i32 0
}
