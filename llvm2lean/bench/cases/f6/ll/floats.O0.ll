; ModuleID = 'll/floats.O0raw.ll'
source_filename = "src/floats.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.c = private unnamed_addr constant [4 x double] [double 1.000000e+00, double -2.500000e+00, double 5.000000e-01, double 1.250000e-01], align 16
@.str = private unnamed_addr constant [19 x i8] c"%f %f %d %u %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  %c = alloca [4 x double], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %c, ptr align 16 @__const.main.c, i64 32, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi double [ 0.000000e+00, %entry ], [ %add, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 10
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %arraydecay = getelementptr inbounds [4 x double], ptr %c, i64 0, i64 0
  %conv = sitofp i32 %i.0 to double
  %mul = fmul double %conv, 2.500000e-01
  %call = call double @horner(ptr noundef %arraydecay, i32 noundef 4, double noundef %mul)
  %add = fadd double %s.0, %call
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %conv1 = fpext float f0x3EAAAAAB to double
  %sub = sub nsw i32 %argc, 1
  %conv3 = sitofp i32 %sub to double
  %div = fdiv double 1.000000e+00, %conv3
  %div4 = fdiv double %conv3, %conv3
  %div5 = fdiv double %conv3, %conv3
  %cmp6 = fcmp une double %div4, %div5
  %conv7 = zext i1 %cmp6 to i32
  %cmp8 = fcmp ogt double %div, 1.000000e+308
  %conv9 = zext i1 %cmp8 to i32
  %call10 = call i32 (ptr, ...) @printf(ptr noundef @.str, double noundef %s.0, double noundef %conv1, i32 noundef -7, i32 noundef 3, i32 noundef %conv9, i32 noundef %conv7)
  %conv11 = fptosi double %s.0 to i32
  %and = and i32 %conv11, 127
  ret i32 %and
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define internal double @horner(ptr noundef %c, i32 noundef %n, double noundef %x) #0 {
entry:
  %sub = sub nsw i32 %n, 1
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %r.0 = phi double [ 0.000000e+00, %entry ], [ %1, %for.inc ]
  %i.0 = phi i32 [ %sub, %entry ], [ %dec, %for.inc ]
  %cmp = icmp sge i32 %i.0, 0
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds double, ptr %c, i64 %idxprom
  %0 = load double, ptr %arrayidx, align 8
  %1 = call double @llvm.fmuladd.f64(double %r.0, double %x, double %0)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %dec = add nsw i32 %i.0, -1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret double %r.0
}

declare i32 @printf(ptr noundef, ...) #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fmuladd.f64(double, double, double) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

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
