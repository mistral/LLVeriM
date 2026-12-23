; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: invalid cast opcode for cast from 'i32' to 'i64'

define i32 @main() {
entry:
  ret i32 0
dead:
  %x = trunc i32 1 to i64
  ret i32 0
}
