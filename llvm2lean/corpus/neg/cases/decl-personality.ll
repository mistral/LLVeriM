; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3212 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Function declaration shouldn't have a personality routine

declare i32 @__gxx_personality_v0(...)
declare void @f() personality ptr @__gxx_personality_v0
define i32 @main() {
entry:
  ret i32 0
}
