; ModuleID = 'll/nan_compare_ult.O0raw.ll'
source_filename = "src/nan_compare_ult.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [5 x i8] c"NaN \00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"%g \00", align 1
@.str.3 = private unnamed_addr constant [5 x i8] c"end\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local double @make_nan(double noundef %z) #0 {
entry:
  %div = fdiv double %z, %z
  ret double %div
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @preds(double noundef %a, double noundef %b) #0 {
entry:
  %cmp = fcmp olt double %a, %b
  %conv = zext i1 %cmp to i32
  %shl = shl i32 %conv, 0
  %or = or i32 0, %shl
  %cmp1 = fcmp ole double %a, %b
  %conv2 = zext i1 %cmp1 to i32
  %shl3 = shl i32 %conv2, 1
  %or4 = or i32 %or, %shl3
  %cmp5 = fcmp oeq double %a, %b
  %conv6 = zext i1 %cmp5 to i32
  %shl7 = shl i32 %conv6, 2
  %or8 = or i32 %or4, %shl7
  %cmp9 = fcmp une double %a, %b
  %conv10 = zext i1 %cmp9 to i32
  %shl11 = shl i32 %conv10, 3
  %or12 = or i32 %or8, %shl11
  %cmp13 = fcmp ogt double %a, %b
  %conv14 = zext i1 %cmp13 to i32
  %shl15 = shl i32 %conv14, 4
  %or16 = or i32 %or12, %shl15
  %cmp17 = fcmp oge double %a, %b
  %conv18 = zext i1 %cmp17 to i32
  %shl19 = shl i32 %conv18, 5
  %or20 = or i32 %or16, %shl19
  %cmp21 = fcmp olt double %a, %b
  %lnot = xor i1 %cmp21, true
  %lnot.ext = zext i1 %lnot to i32
  %shl23 = shl i32 %lnot.ext, 6
  %or24 = or i32 %or20, %shl23
  %cmp25 = fcmp une double %a, %a
  %conv26 = zext i1 %cmp25 to i32
  %shl27 = shl i32 %conv26, 7
  %or28 = or i32 %or24, %shl27
  ret i32 %or28
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @isort(ptr noundef %v, i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 1, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds double, ptr %v, i64 %idxprom
  %0 = load double, ptr %arrayidx, align 8
  %sub = sub nsw i32 %i.0, 1
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.body
  %j.0 = phi i32 [ %sub, %for.body ], [ %dec, %while.body ]
  %cmp1 = icmp sge i32 %j.0, 0
  br i1 %cmp1, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %idxprom2 = sext i32 %j.0 to i64
  %arrayidx3 = getelementptr inbounds double, ptr %v, i64 %idxprom2
  %1 = load double, ptr %arrayidx3, align 8
  %cmp4 = fcmp oge double %0, %1
  %lnot = xor i1 %cmp4, true
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %2 = phi i1 [ false, %while.cond ], [ %lnot, %land.rhs ]
  br i1 %2, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  %idxprom5 = sext i32 %j.0 to i64
  %arrayidx6 = getelementptr inbounds double, ptr %v, i64 %idxprom5
  %3 = load double, ptr %arrayidx6, align 8
  %add = add nsw i32 %j.0, 1
  %idxprom7 = sext i32 %add to i64
  %arrayidx8 = getelementptr inbounds double, ptr %v, i64 %idxprom7
  store double %3, ptr %arrayidx8, align 8
  %dec = add nsw i32 %j.0, -1
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %land.end
  %add9 = add nsw i32 %j.0, 1
  %idxprom10 = sext i32 %add9 to i64
  %arrayidx11 = getelementptr inbounds double, ptr %v, i64 %idxprom10
  store double %0, ptr %arrayidx11, align 8
  br label %for.inc

for.inc:                                          ; preds = %while.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %v = alloca [6 x double], align 16
  %call = call double @make_nan(double noundef 0.000000e+00)
  %call1 = call i32 @preds(double noundef %call, double noundef 1.000000e+00)
  %call2 = call i32 @preds(double noundef 1.000000e+00, double noundef %call)
  %call3 = call i32 @preds(double noundef %call, double noundef %call)
  %call4 = call i32 @preds(double noundef 1.000000e+00, double noundef 2.000000e+00)
  %call5 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4)
  store double 3.000000e+00, ptr %v, align 8
  %arrayinit.element = getelementptr inbounds double, ptr %v, i64 1
  store double 1.000000e+00, ptr %arrayinit.element, align 8
  %arrayinit.element6 = getelementptr inbounds double, ptr %v, i64 2
  store double %call, ptr %arrayinit.element6, align 8
  %arrayinit.element7 = getelementptr inbounds double, ptr %v, i64 3
  store double 2.000000e+00, ptr %arrayinit.element7, align 8
  %arrayinit.element8 = getelementptr inbounds double, ptr %v, i64 4
  store double 5.000000e-01, ptr %arrayinit.element8, align 8
  %arrayinit.element9 = getelementptr inbounds double, ptr %v, i64 5
  store double %call, ptr %arrayinit.element9, align 8
  %arraydecay = getelementptr inbounds [6 x double], ptr %v, i64 0, i64 0
  call void @isort(ptr noundef %arraydecay, i32 noundef 6)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 6
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [6 x double], ptr %v, i64 0, i64 %idxprom
  %0 = load double, ptr %arrayidx, align 8
  %idxprom10 = sext i32 %i.0 to i64
  %arrayidx11 = getelementptr inbounds [6 x double], ptr %v, i64 0, i64 %idxprom10
  %1 = load double, ptr %arrayidx11, align 8
  %cmp12 = fcmp une double %0, %1
  br i1 %cmp12, label %if.then, label %if.else

if.then:                                          ; preds = %for.body
  %call13 = call i32 (ptr, ...) @printf(ptr noundef @.str.1)
  br label %if.end

if.else:                                          ; preds = %for.body
  %idxprom14 = sext i32 %i.0 to i64
  %arrayidx15 = getelementptr inbounds [6 x double], ptr %v, i64 0, i64 %idxprom14
  %2 = load double, ptr %arrayidx15, align 8
  %call16 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, double noundef %2)
  br label %if.end

if.end:                                           ; preds = %if.else, %if.then
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  %call17 = call i32 (ptr, ...) @printf(ptr noundef @.str.3)
  %add = add nsw i32 %call1, %call2
  %add18 = add nsw i32 %add, %call3
  %add19 = add nsw i32 %add18, %call4
  %and = and i32 %add19, 255
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
