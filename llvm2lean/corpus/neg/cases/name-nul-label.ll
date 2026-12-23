; Hand-written negative case (scripts/neg): a NUL byte in a quoted label.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: NUL character is not allowed in names

define i32 @main() {
entry:
  ret i32 0
"a\00b":
  ret i32 1
}
