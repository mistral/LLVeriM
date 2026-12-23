; ModuleID = 'c107-contract-cross.ll'
source_filename = "c107-contract-cross.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define double @viaslot(double %a, double %b, double %c) {
  %p = alloca double, align 8
  %m = fmul contract double %a, %b
  store double %m, ptr %p, align 8
  %r = fadd contract double %m, %c
  ret double %r
}

define double @viamem(ptr %p, double %a, double %b, double %c) {
  %m = fmul contract double %a, %b
  store double %m, ptr %p, align 8
  %r = fadd contract double %m, %c
  ret double %r
}

define internal double @g(double %a, double %b) {
  %m = fmul contract double %a, %b
  ret double %m
}

define double @viacall(double %a, double %b, double %c) {
  %l = call double @g(double %a, double %b)
  %r = fadd contract double %l, %c
  ret double %r
}

define i32 @main() {
  %p = alloca double, align 8
  %x = call double @viaslot(double 2.000000e+00, double 3.000000e+00, double 1.000000e+00)
  %y = call double @viamem(ptr %p, double 2.000000e+00, double 3.000000e+00, double 1.000000e+00)
  %z = call double @viacall(double 2.000000e+00, double 3.000000e+00, double 1.000000e+00)
  %s = fadd double %x, %y
  %t = fadd double %s, %z
  %r = fptosi double %t to i32
  ret i32 %r
}
