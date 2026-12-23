; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:4134 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: inreg attribute not allowed in

declare tailcc i32 @g(i32 inreg)
define tailcc i32 @f(i32 inreg %x) {
entry:
  %r = musttail call tailcc i32 @g(i32 inreg %x)
  ret i32 %r
}
define i32 @main() {
entry:
  ret i32 0
}
