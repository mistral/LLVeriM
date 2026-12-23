; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:844 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: available_externally alias must point to available_externally global value

@g = global i32 1
@a = available_externally alias i32, ptr @g
define i32 @main() {
entry:
  ret i32 0
}
