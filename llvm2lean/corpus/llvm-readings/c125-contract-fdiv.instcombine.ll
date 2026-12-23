; ModuleID = 'c125-contract-fdiv.ll'
source_filename = "c125-contract-fdiv.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define double @viadiv(double %a, double %c) {
  %q = fmul contract double %a, 5.000000e-01
  %r = fadd contract double %q, %c
  ret double %r
}

define double @keep(double %a, double %c) {
  %q = fdiv contract double %a, 3.000000e+00
  %r = fadd contract double %q, %c
  ret double %r
}

define double @plain(double %a, double %c) {
  %q = fmul double %a, 5.000000e-01
  %r = fadd contract double %q, %c
  ret double %r
}

define i32 @main() {
  %x = call double @viadiv(double 8.000000e+00, double 1.000000e+00)
  %y = call double @keep(double 9.000000e+00, double 1.000000e+00)
  %z = call double @plain(double 8.000000e+00, double 1.000000e+00)
  %s = fadd double %x, %y
  %t = fadd double %s, %z
  %r = fptosi double %t to i32
  ret i32 %r
}
