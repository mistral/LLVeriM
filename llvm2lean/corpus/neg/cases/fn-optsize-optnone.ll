; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2367 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'optsize and optnone' are incompatible!

declare void @f() noinline optnone optsize
define i32 @main() {
entry:
  ret i32 0
}
