; ModuleID = 'll/int_to_float.O0raw.ll'
source_filename = "src/int_to_float.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%g %u %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local double @i2d(i64 noundef %x) #0 {
entry:
  %conv = sitofp i64 %x to double
  ret double %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local double @u2d(i64 noundef %x) #0 {
entry:
  %conv = uitofp i64 %x to double
  ret double %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local float @i2f(i32 noundef %x) #0 {
entry:
  %conv = sitofp i32 %x to float
  ret float %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local float @d2f(double noundef %x) #0 {
entry:
  %conv = fptrunc double %x to float
  ret float %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local double @f2d(float noundef %x) #0 {
entry:
  %conv = fpext float %x to double
  ret double %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call double @i2d(i64 noundef 9007199254740993)
  call void @show(double noundef %call)
  %call1 = call double @i2d(i64 noundef 9007199254740995)
  call void @show(double noundef %call1)
  %call2 = call double @i2d(i64 noundef -9007199254740995)
  call void @show(double noundef %call2)
  %call3 = call double @u2d(i64 noundef -1)
  call void @show(double noundef %call3)
  %call4 = call float @i2f(i32 noundef 16777217)
  %call5 = call double @f2d(float noundef %call4)
  call void @show(double noundef %call5)
  %call6 = call float @d2f(double noundef 1.000000e-01)
  %call7 = call double @f2d(float noundef %call6)
  call void @show(double noundef %call7)
  %call8 = call float @d2f(double noundef f0x3696D601AD376AB9)
  %call9 = call double @f2d(float noundef %call8)
  call void @show(double noundef %call9)
  %call10 = call float @d2f(double noundef f0x48078287F49C4A1D)
  %call11 = call double @f2d(float noundef %call10)
  call void @show(double noundef %call11)
  %call12 = call float @d2f(double noundef -0.000000e+00)
  %call13 = call double @f2d(float noundef %call12)
  call void @show(double noundef %call13)
  ret i32 0
}

; Function Attrs: noinline nounwind uwtable
define internal void @show(double noundef %x) #0 {
entry:
  %x.addr = alloca double, align 8
  %b = alloca i64, align 8
  store double %x, ptr %x.addr, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %b, ptr align 8 %x.addr, i64 8, i1 false)
  %0 = load double, ptr %x.addr, align 8
  %1 = load i64, ptr %b, align 8
  %shr = lshr i64 %1, 32
  %conv = trunc i64 %shr to i32
  %2 = load i64, ptr %b, align 8
  %conv1 = trunc i64 %2 to i32
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, double noundef %0, i32 noundef %conv, i32 noundef %conv1)
  ret void
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
