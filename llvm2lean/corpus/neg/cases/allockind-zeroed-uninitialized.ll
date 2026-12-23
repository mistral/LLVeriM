; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2470 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: can't be both zeroed and uninitialized

declare ptr @f(i64) allockind("alloc,zeroed,uninitialized")
define i32 @main() {
entry:
  ret i32 0
}
