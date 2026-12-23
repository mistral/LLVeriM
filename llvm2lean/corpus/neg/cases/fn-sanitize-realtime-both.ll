; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2377 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'sanitize_realtime and sanitize_realtime_blocking' are incompatible!

declare void @f() sanitize_realtime sanitize_realtime_blocking
define i32 @main() {
entry:
  ret i32 0
}
