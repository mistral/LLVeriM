; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: use of undefined value '%nope'

define i32 @main() {
entry:
  ret i32 0
dead:
  %x = add i32 %nope, 1
  ret i32 %x
}
