; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: select condition must be i1 or <n x i1>

define i32 @main() {
entry:
  ret i32 0
dead:
  %x = select i32 1, i32 2, i32 3
  ret i32 %x
}
