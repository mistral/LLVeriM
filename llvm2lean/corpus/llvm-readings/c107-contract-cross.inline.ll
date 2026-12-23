; ModuleID = 'c107-contract-cross.ll'
source_filename = "c107-contract-cross.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define double @viaslot(double %a, double %b, double %c) {
  %p = alloca double, align 8
  %m = fmul contract double %a, %b
  store double %m, ptr %p, align 8
  %l = load double, ptr %p, align 8
  %r = fadd contract double %l, %c
  ret double %r
}

define double @viamem(ptr %p, double %a, double %b, double %c) {
  %m = fmul contract double %a, %b
  store double %m, ptr %p, align 8
  %l = load double, ptr %p, align 8
  %r = fadd contract double %l, %c
  ret double %r
}

define double @viacall(double %a, double %b, double %c) {
  %m.i = fmul contract double %a, %b
  %r = fadd contract double %m.i, %c
  ret double %r
}

define i32 @main() {
  %p.i = alloca double, align 8
  %p = alloca double, align 8
  call void @llvm.lifetime.start.p0(ptr %p.i)
  store double 6.000000e+00, ptr %p.i, align 8
  %l.i = load double, ptr %p.i, align 8
  %r.i = fadd contract double %l.i, 1.000000e+00
  call void @llvm.lifetime.end.p0(ptr %p.i)
  store double 6.000000e+00, ptr %p, align 8
  %l.i1 = load double, ptr %p, align 8
  %r.i2 = fadd contract double %l.i1, 1.000000e+00
  %s = fadd double %r.i, %r.i2
  %t = fadd double %s, 7.000000e+00
  %r = fptosi double %t to i32
  ret i32 %r
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #0

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #0

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
