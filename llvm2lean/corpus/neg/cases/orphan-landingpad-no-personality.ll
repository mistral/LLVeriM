; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:4879 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: LandingPadInst needs to be in a function with a personality.

define i32 @main() {
entry:
  ret i32 0
orphan:
  %lp = landingpad { ptr, i32 } cleanup
  ret i32 0
}
