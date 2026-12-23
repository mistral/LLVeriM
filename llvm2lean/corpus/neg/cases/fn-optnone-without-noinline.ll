; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2364 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attribute 'optnone' requires 'noinline'!

declare void @f() optnone
define i32 @main() {
entry:
  ret i32 0
}
