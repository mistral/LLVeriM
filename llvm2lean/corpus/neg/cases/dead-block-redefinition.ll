; Hand-written negative case (scripts/neg): a local defined twice, once in an unreachable block. The
; parser rejects it ("redefinition of local value"), before the elaborator drops the block.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: multiple definition of local value named 'x'

define i32 @main() {
entry:
  %x = add i32 1, 2
  ret i32 %x
dead:
  %x = add i32 3, 4
  ret i32 %x
}
