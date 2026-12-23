; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:3299 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: intrinsic argument 1 type (matching overload type 0) expected i32, but got i64

declare i32 @llvm.umax.i32(i32, i64)
define i32 @main() {
entry:
  ret i32 0
}
