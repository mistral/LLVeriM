; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Catch operand does not have pointer type!

declare i32 @__gxx_personality_v0(...)
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
orphan:
  %lp = landingpad { ptr, i32 } catch i32 7
  ret i32 0
}
