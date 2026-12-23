; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:3749 (llvmorg-23.1.3).
; llvm2lean-run accepts it: corpus/neg/known.tsv lists it.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: forward references to non-struct type

@x = external global %t
%t = type i32
define i32 @main() {
entry:
  ret i32 0
}
