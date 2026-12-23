; Hand-written negative case (scripts/neg).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: LandingPadInst not the first non-PHI instruction in the block.

declare i32 @__gxx_personality_v0(...)
declare void @g()
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  ret i32 0
d1:
  invoke void @g() to label %d1 unwind label %lp
lp:
  %x = landingpad i32 cleanup
  %y = landingpad i32 cleanup
  ret i32 1
}
