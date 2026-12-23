; Expanded by scripts/difftest/expand_lit.py from divrem_ub1.ll, RUN line 0.
; RUN: sed 's/sdiv/sdiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/sdiv/udiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/sdiv/srem/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/sdiv/urem/g' %s | not llubi --verbose 2>&1 | FileCheck %s

define void @main() {
  %res = sdiv <2 x i32> splat(i32 10), zeroinitializer
  ret void
}
; CHECK: Entering function: main
; CHECK-NEXT: Stacktrace:
; CHECK-NEXT: #0 %res = {{sdiv|udiv|srem|urem}} <2 x i32> splat (i32 10), zeroinitializer at @main <stdin>:7
; CHECK-NEXT: Immediate UB detected: Division by zero.
; CHECK-NEXT: error: Execution of function 'main' failed.
