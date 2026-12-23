; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:4232 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: cannot guarantee tail call due to mismatched ABI impacting function attributes

declare void @g(ptr byval(i32))
define void @f(ptr %p) {
entry:
  musttail call void @g(ptr byval(i32) %p)
  ret void
}
define i32 @main() {
entry:
  ret i32 0
}
