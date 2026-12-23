; Expanded by scripts/difftest/expand_lit.py from divrem_ub2.ll, RUN line 2.
; RUN: sed 's/srem/sdiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/srem/udiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/srem/srem/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/srem/urem/g' %s | not llubi --verbose 2>&1 | FileCheck %s

define void @main() {
  %res = srem i32 10, poison
  ret void
}
; CHECK: Entering function: main
; CHECK-NEXT: Stacktrace:
; CHECK-NEXT: #0 %res = {{sdiv|udiv|srem|urem}} i32 10, poison at @main <stdin>:7
; CHECK-NEXT: Immediate UB detected: Division by zero (refine RHS to 0).
; CHECK-NEXT: error: Execution of function 'main' failed.
