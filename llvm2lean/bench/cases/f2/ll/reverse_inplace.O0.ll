; ModuleID = 'll/reverse_inplace.O0raw.ll'
source_filename = "src/reverse_inplace.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [5 x i32] [i32 1, i32 2, i32 3, i32 4, i32 5], align 16
@__const.main.b = private unnamed_addr constant [4 x i32] [i32 10, i32 20, i32 30, i32 40], align 16

; Function Attrs: noinline nounwind uwtable
define dso_local void @reverse(ptr noundef %a, i32 noundef %n) #0 {
entry:
  %cmp = icmp eq i32 %n, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %while.end

if.end:                                           ; preds = %entry
  %sub = sub i32 %n, 1
  br label %while.cond

while.cond:                                       ; preds = %while.body, %if.end
  %i.0 = phi i32 [ 0, %if.end ], [ %inc, %while.body ]
  %j.0 = phi i32 [ %sub, %if.end ], [ %dec, %while.body ]
  %cmp1 = icmp ult i32 %i.0, %j.0
  br i1 %cmp1, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %idxprom = zext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %idxprom2 = zext i32 %j.0 to i64
  %arrayidx3 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom2
  %1 = load i32, ptr %arrayidx3, align 4
  %idxprom4 = zext i32 %i.0 to i64
  %arrayidx5 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom4
  store i32 %1, ptr %arrayidx5, align 4
  %idxprom6 = zext i32 %j.0 to i64
  %arrayidx7 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom6
  store i32 %0, ptr %arrayidx7, align 4
  %inc = add i32 %i.0, 1
  %dec = add i32 %j.0, -1
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond, %if.then
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [5 x i32], align 16
  %b = alloca [4 x i32], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %a, ptr align 16 @__const.main.a, i64 20, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %b, ptr align 16 @__const.main.b, i64 16, i1 false)
  %arraydecay = getelementptr inbounds [5 x i32], ptr %a, i64 0, i64 0
  call void @reverse(ptr noundef %arraydecay, i32 noundef 5)
  %arraydecay1 = getelementptr inbounds [4 x i32], ptr %b, i64 0, i64 0
  call void @reverse(ptr noundef %arraydecay1, i32 noundef 4)
  %arraydecay2 = getelementptr inbounds [5 x i32], ptr %a, i64 0, i64 0
  call void @reverse(ptr noundef %arraydecay2, i32 noundef 0)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %s.0 = phi i32 [ 0, %entry ], [ %add3, %for.inc ]
  %cmp = icmp slt i32 %i.0, 5
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %add = add nsw i32 %i.0, 1
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [5 x i32], ptr %a, i64 0, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %mul = mul nsw i32 %add, %0
  %add3 = add nsw i32 %s.0, %mul
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  br label %for.cond5

for.cond5:                                        ; preds = %for.inc13, %for.end
  %s.1 = phi i32 [ %s.0, %for.end ], [ %add12, %for.inc13 ]
  %i4.0 = phi i32 [ 0, %for.end ], [ %inc14, %for.inc13 ]
  %cmp6 = icmp slt i32 %i4.0, 4
  br i1 %cmp6, label %for.body7, label %for.end15

for.body7:                                        ; preds = %for.cond5
  %add8 = add nsw i32 %i4.0, 1
  %idxprom9 = sext i32 %i4.0 to i64
  %arrayidx10 = getelementptr inbounds [4 x i32], ptr %b, i64 0, i64 %idxprom9
  %1 = load i32, ptr %arrayidx10, align 4
  %mul11 = mul nsw i32 %add8, %1
  %add12 = add nsw i32 %s.1, %mul11
  br label %for.inc13

for.inc13:                                        ; preds = %for.body7
  %inc14 = add nsw i32 %i4.0, 1
  br label %for.cond5, !llvm.loop !8

for.end15:                                        ; preds = %for.cond5
  ret i32 %s.1
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }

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
