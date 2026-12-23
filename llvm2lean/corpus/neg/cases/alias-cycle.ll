; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:857 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Aliases cannot form a cycle

@a = alias i32, ptr @b
@b = alias i32, ptr @a
define i32 @main() {
entry:
  ret i32 0
}
