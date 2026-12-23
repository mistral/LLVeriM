; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:5971 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: assume with operand bundles must have i1 true condition

declare void @llvm.assume(i1)
define i32 @main() {
entry:
  %p = alloca i32
  call void @llvm.assume(i1 false) [ "align"(ptr %p, i64 4) ]
  ret i32 0
}
