; Hand-written negative case (scripts/neg) for the LLVM check at Verifier.cpp:890 (llvmorg-23.1.3).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Aliasee should be either GlobalValue or ConstantExpr

@a = alias i32, ptr null
define i32 @main() {
entry:
  ret i32 0
}
