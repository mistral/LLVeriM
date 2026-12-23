; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:4420,
; LLParser.cpp:9351 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: invalid getelementptr indices

define i32 @main() {
entry:
  %p = alloca { i32, i32 }
  %q = getelementptr { i32, i32 }, ptr %p, i64 0, i64 1
  ret i32 0
}
