; Hand-written negative case (scripts/neg): a switch case whose type is not the condition's.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Switch constants must all be same type as switch value!

define i32 @main() {
entry:
  switch i8 1, label %d [ i32 257, label %a ]
a:
  ret i32 1
d:
  ret i32 0
}
