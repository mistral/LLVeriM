; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:3856 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: size too large for vector

@g = external global <4294967296 x i32>
define i32 @main() {
entry:
  ret i32 0
}
