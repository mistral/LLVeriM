; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: LandingPadInst not the first non-PHI instruction in the block.

define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
d1:
  %a = add i32 1, 2
  %x = landingpad i32 cleanup
  ret i32 1
}
declare i32 @__gxx_personality_v0(...)
