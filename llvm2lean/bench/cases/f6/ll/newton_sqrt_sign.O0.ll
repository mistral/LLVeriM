; ModuleID = 'll/newton_sqrt_sign.O0raw.ll'
source_filename = "src/newton_sqrt_sign.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%g %u %u\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local double @newton_sqrt(double noundef %a) #0 {
entry:
  %cmp = fcmp ole double %a, 0.000000e+00
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %cmp1 = fcmp ogt double %a, 1.000000e+00
  br i1 %cmp1, label %cond.true, label %cond.false

cond.true:                                        ; preds = %if.end
  br label %cond.end

cond.false:                                       ; preds = %if.end
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi double [ %a, %cond.true ], [ 1.000000e+00, %cond.false ]
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %cond.end
  %x.0 = phi double [ %cond, %cond.end ], [ %mul, %for.inc ]
  %i.0 = phi i32 [ 0, %cond.end ], [ %inc, %for.inc ]
  %cmp2 = icmp slt i32 %i.0, 64
  br i1 %cmp2, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %div = fdiv double %a, %x.0
  %sub = fsub double %x.0, %div
  %mul = fmul double 5.000000e-01, %sub
  %cmp3 = fcmp oeq double %mul, %x.0
  br i1 %cmp3, label %if.then4, label %if.end5

if.then4:                                         ; preds = %for.body
  br label %for.end

if.end5:                                          ; preds = %for.body
  br label %for.inc

for.inc:                                          ; preds = %if.end5
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %if.then4, %for.cond
  br label %return

return:                                           ; preds = %for.end, %if.then
  %retval.0 = phi double [ 0.000000e+00, %if.then ], [ %x.0, %for.end ]
  ret double %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call double @newton_sqrt(double noundef 2.000000e+00)
  %call1 = call double @newton_sqrt(double noundef 9.000000e+00)
  %call2 = call double @newton_sqrt(double noundef 1.000000e+10)
  %call3 = call double @newton_sqrt(double noundef 2.500000e-01)
  call void @show(double noundef %call)
  call void @show(double noundef %call1)
  call void @show(double noundef %call2)
  call void @show(double noundef %call3)
  %div = fdiv double %call2, 1.000000e+05
  %add = fadd double %call1, %div
  %conv = fptosi double %add to i32
  ret i32 %conv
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
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
