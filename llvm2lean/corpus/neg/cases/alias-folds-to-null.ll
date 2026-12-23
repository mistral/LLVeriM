; Hand-written negative case (scripts/neg). LLParser folds the aliasee to null, which is neither a
; GlobalValue nor a ConstantExpr.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: Aliasee should be either GlobalValue or ConstantExpr

@a = alias i32, inttoptr (i64 0 to ptr)
define i32 @main() {
entry:
  ret i32 0
}
