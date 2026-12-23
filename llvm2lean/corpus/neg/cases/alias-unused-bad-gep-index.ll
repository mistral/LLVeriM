; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: invalid getelementptr indices

@s = global {i32, i32} {i32 5, i32 7}
@a = alias i32, getelementptr ({i32, i32}, ptr @s, i64 0, i64 1)
define i32 @main() {
  ret i32 0
}
