; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2322 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'sret' is not on first or second parameter!

declare void @f(i32, i32, ptr sret(i32))
define i32 @main() {
entry:
  ret i32 0
}
