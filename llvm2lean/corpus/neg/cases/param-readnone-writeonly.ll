; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:2125 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Attributes 'readnone and writeonly' are incompatible!

declare void @f(ptr readnone writeonly)
define i32 @main() {
entry:
  ret i32 0
}
