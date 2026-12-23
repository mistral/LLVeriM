; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:5991 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: second argument should be an integer with a maximum width of 64 bits

declare void @llvm.assume(i1)
define i32 @main() {
entry:
  %p = alloca i32
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i128 4) ]
  ret i32 0
}
