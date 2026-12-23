; Hand-written negative case (scripts/neg): an invalid statement in an unreachable block, which LLVM
; checks like any other.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Switch constants must all be same type as switch value!

define i32 @main() {
entry:
  ret i32 0
dead:
  switch i32 1, label %entry2 [ i8 1, label %entry2 ]
entry2:
  ret i32 0
}
