; ModuleID = 'll/fastmath_nofpclass.O0raw.ll'
source_filename = "src/fastmath_nofpclass.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local nofpclass(nan inf) double @scale(double noundef nofpclass(nan inf) %x) #0 {
entry:
  %mul = fmul nnan ninf double %x, 2.000000e+00
  ret double %mul
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %bits = alloca i64, align 8
  %x = alloca double, align 8
  %sub = sub nsw i32 %argc, 1
  %conv = sext i32 %sub to i64
  %add = add i64 9221120237041090560, %conv
  store i64 %add, ptr %bits, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %x, ptr align 8 %bits, i64 8, i1 false)
  %0 = load double, ptr %x, align 8
  %call = call nnan ninf nofpclass(nan inf) double @scale(double noundef nofpclass(nan inf) %0)
  %cmp = fcmp nnan ninf ogt double %call, 0.000000e+00
  %conv1 = zext i1 %cmp to i32
  %call2 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %conv1)
  ret i32 0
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
