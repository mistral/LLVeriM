; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:852 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Alias must point to a definition

@g = external global i32
@a = alias i32, ptr @g
define i32 @use() {
entry:
  %v = load i32, ptr @a
  ret i32 %v
}
define i32 @main() {
entry:
  ret i32 0
}
