; Expanded by scripts/difftest/expand_lit.py from divrem_ub1.ll, RUN line 1.
; RUN: sed 's/udiv/sdiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/udiv/udiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/udiv/srem/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/udiv/urem/g' %s | not llubi --verbose 2>&1 | FileCheck %s

define void @main() {
  %res = udiv <2 x i32> splat(i32 10), zeroinitializer
  ret void
}
; CHECK: Entering function: main
; CHECK-NEXT: Stacktrace:
; CHECK-NEXT: #0 %res = {{sdiv|udiv|srem|urem}} <2 x i32> splat (i32 10), zeroinitializer at @main <stdin>:7
; CHECK-NEXT: Immediate UB detected: Division by zero.
; CHECK-NEXT: error: Execution of function 'main' failed.
