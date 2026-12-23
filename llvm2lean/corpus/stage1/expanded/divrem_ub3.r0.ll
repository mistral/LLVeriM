; Expanded by scripts/difftest/expand_lit.py from divrem_ub3.ll, RUN line 0.
; RUN: sed 's/sdiv/sdiv/g' %s | not llubi --verbose 2>&1 | FileCheck %s
; RUN: sed 's/sdiv/srem/g' %s | not llubi --verbose 2>&1 | FileCheck %s

define void @main() {
  %res = sdiv i8 -128, -1
  ret void
}
; CHECK: Entering function: main
; CHECK-NEXT: Stacktrace:
; CHECK-NEXT: #0 %res = {{sdiv|udiv|srem|urem}} i8 -128, -1 at @main <stdin>:5
; CHECK-NEXT: Immediate UB detected: Signed division overflow.
; CHECK-NEXT: error: Execution of function 'main' failed.
