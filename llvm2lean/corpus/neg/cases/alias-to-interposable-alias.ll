; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:859 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Alias cannot point to an interposable alias

@g = global i32 1
@b = weak alias i32, ptr @g
@a = alias i32, ptr @b
define i32 @main() {
entry:
  ret i32 0
}
