; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2147 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes writable and readonly are incompatible!

declare void @f(ptr writable readonly)
define i32 @main() {
entry:
  ret i32 0
}
