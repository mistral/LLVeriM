; Hand-written negative case (scripts/neg): a NUL byte in a quoted comdat name.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: NUL character is not allowed in names

$"c\00d" = comdat any
@g = global i32 0, comdat($"c\00d")

define i32 @main() {
  ret i32 0
}
