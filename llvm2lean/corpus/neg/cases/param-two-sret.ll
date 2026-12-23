; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2321 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Cannot have multiple 'sret' parameters!

declare void @f(ptr sret(i32), ptr sret(i32))
define i32 @main() {
entry:
  ret i32 0
}
