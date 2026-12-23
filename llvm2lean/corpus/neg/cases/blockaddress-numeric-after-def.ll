; Hand-written negative case (scripts/neg) for the LLVM check at LLParser.cpp:4461 (llvmorg-23.1.3).
; llvm2lean-run accepts it: corpus/neg/known.tsv lists it.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: cannot take address of numeric label after the function is defined

define void @f() {
entry:
  br label %0
0:
  ret void
}
@ba = global ptr blockaddress(@f, %0)
define i32 @main() {
entry:
  ret i32 0
}
