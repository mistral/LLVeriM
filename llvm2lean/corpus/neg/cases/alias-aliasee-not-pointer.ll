; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:1287 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: An alias or ifunc must have pointer type

@a = alias i32, i32 0
define i32 @main() {
entry:
  ret i32 0
}
