; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: floating point constant invalid for type

define i32 @main() {
  ret i32 0
}
!llvm.ident = !{!0}
!0 = !{float 0x7FF0000000000001}
