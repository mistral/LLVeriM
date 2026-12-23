; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2466 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: doesn't allow uninitialized, zeroed, or aligned modifiers

declare void @f(ptr) allockind("free,zeroed")
define i32 @main() {
entry:
  ret i32 0
}
