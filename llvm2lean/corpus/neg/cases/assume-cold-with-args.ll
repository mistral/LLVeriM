; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:6004 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: cold assumptions should have no arguments

declare void @llvm.assume(i1)
define i32 @main() {
entry:
  call void @llvm.assume(i1 true) [ "cold"(i32 1) ]
  ret i32 0
}
