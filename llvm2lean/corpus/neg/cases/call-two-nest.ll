; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3983 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: More than one parameter has attribute nest!

declare void @f(ptr, ptr)
define i32 @main() {
entry:
  %p = alloca i32
  call void @f(ptr nest %p, ptr nest %p)
  ret i32 0
}
