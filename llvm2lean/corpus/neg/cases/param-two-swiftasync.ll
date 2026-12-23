; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2333 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Cannot have multiple 'swiftasync' parameters!

declare void @f(ptr swiftasync, ptr swiftasync)
define i32 @main() {
entry:
  ret i32 0
}
