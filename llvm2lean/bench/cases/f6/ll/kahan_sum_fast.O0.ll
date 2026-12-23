; ModuleID = 'll/kahan_sum_fast.O0raw.ll'
source_filename = "src/kahan_sum_fast.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%g %u %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local nofpclass(nan inf) double @kahan(ptr noundef %v, i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %sum.0 = phi nsz double [ 0.000000e+00, %entry ], [ %add, %for.inc ]
  %c.0 = phi nsz double [ 0.000000e+00, %entry ], [ %sub2, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds double, ptr %v, i64 %idxprom
  %0 = load double, ptr %arrayidx, align 8
  %sub = fsub fast double %0, %c.0
  %add = fadd fast double %sum.0, %sub
  %sub1 = fsub fast double %add, %sum.0
  %sub2 = fsub fast double %sub1, %sub
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret double %sum.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local nofpclass(nan inf) double @naive(ptr noundef %v, i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi nsz double [ 0.000000e+00, %entry ], [ %add, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds double, ptr %v, i64 %idxprom
  %0 = load double, ptr %arrayidx, align 8
  %add = fadd fast double %s.0, %0
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret double %s.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %v = alloca [11 x double], align 16
  %conv = sitofp fast i32 %argc to double
  %arrayidx = getelementptr inbounds [11 x double], ptr %v, i64 0, i64 0
  store double %conv, ptr %arrayidx, align 16
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 11
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds [11 x double], ptr %v, i64 0, i64 %idxprom
  store double f0x3C9CD2B297D889BC, ptr %arrayidx2, align 8
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  %arraydecay = getelementptr inbounds [11 x double], ptr %v, i64 0, i64 0
  %call = call fast nofpclass(nan inf) double @kahan(ptr noundef %arraydecay, i32 noundef 11)
  %arraydecay3 = getelementptr inbounds [11 x double], ptr %v, i64 0, i64 0
  %call4 = call fast nofpclass(nan inf) double @naive(ptr noundef %arraydecay3, i32 noundef 11)
  call void @show(double noundef nofpclass(nan inf) %call)
  call void @show(double noundef nofpclass(nan inf) %call4)
  ret i32 0
}

; Function Attrs: noinline nounwind uwtable
define internal void @show(double noundef nofpclass(nan inf) %x) #0 {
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
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, double noundef nofpclass(nan inf) %0, i32 noundef %conv, i32 noundef %conv1)
  ret void
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-signed-zeros-fp-math"="true" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "frame-pointer"="all" "no-signed-zeros-fp-math"="true" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
