; ModuleID = 'll/nan_sign.O0raw.ll'
source_filename = "src/nan_sign.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local double @make_nan(double noundef %z) #0 {
entry:
  %div = fdiv double %z, %z
  ret double %div
}

; Function Attrs: noinline nounwind uwtable
define dso_local double @add_one(double noundef %x) #0 {
entry:
  %add = fadd double %x, 1.000000e+00
  ret double %add
}

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @bits_of(double noundef %x) #0 {
entry:
  %x.addr = alloca double, align 8
  %b = alloca i64, align 8
  store double %x, ptr %x.addr, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %b, ptr align 8 %x.addr, i64 8, i1 false)
  %0 = load i64, ptr %b, align 8
  ret i64 %0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %pb = alloca i64, align 8
  %p = alloca double, align 8
  %sub = sub nsw i32 %argc, 1
  %conv = sitofp i32 %sub to double
  %call = call double @make_nan(double noundef %conv)
  %call1 = call i64 @bits_of(double noundef %call)
  %shr = lshr i64 %call1, 63
  %conv2 = trunc i64 %shr to i32
  %fneg = fneg double %call
  %call3 = call i64 @bits_of(double noundef %fneg)
  %shr4 = lshr i64 %call3, 63
  %conv5 = trunc i64 %shr4 to i32
  %sub6 = sub nsw i32 %argc, 1
  %conv7 = sext i32 %sub6 to i64
  %add = add i64 9221120237041095220, %conv7
  store i64 %add, ptr %pb, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %p, ptr align 8 %pb, i64 8, i1 false)
  %0 = load double, ptr %p, align 8
  %call8 = call double @add_one(double noundef %0)
  %call9 = call i64 @bits_of(double noundef %call8)
  %and = and i64 %call9, 4503599627370495
  %cmp = icmp eq i64 %and, 2251799813689908
  %conv10 = zext i1 %cmp to i32
  %cmp11 = icmp eq i64 %and, 2251799813685248
  %conv12 = zext i1 %cmp11 to i32
  %xor = xor i32 %conv2, %conv5
  %add13 = add nsw i32 %conv10, %conv12
  %call14 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %xor, i32 noundef %add13)
  %mul = mul nsw i32 %conv2, 2
  %add15 = add nsw i32 %mul, %conv10
  ret i32 %add15
}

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
