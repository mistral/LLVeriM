; ModuleID = 'll/vla_loop.O0raw.ll'
source_filename = "src/vla_loop.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @tri(i32 noundef %n) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc14, %entry
  %k.0 = phi i32 [ 1, %entry ], [ %inc15, %for.inc14 ]
  %s.0 = phi i32 [ 0, %entry ], [ %s.1, %for.inc14 ]
  %cmp = icmp sle i32 %k.0, %n
  br i1 %cmp, label %for.body, label %for.end16

for.body:                                         ; preds = %for.cond
  %0 = zext i32 %k.0 to i64
  %1 = call ptr @llvm.stacksave.p0()
  %vla = alloca i32, i64 %0, align 16
  br label %for.cond1

for.cond1:                                        ; preds = %for.inc, %for.body
  %i.0 = phi i32 [ 0, %for.body ], [ %inc, %for.inc ]
  %cmp2 = icmp slt i32 %i.0, %k.0
  br i1 %cmp2, label %for.body3, label %for.end

for.body3:                                        ; preds = %for.cond1
  %add = add nsw i32 %i.0, 1
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %vla, i64 %idxprom
  store i32 %add, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body3
  %inc = add nsw i32 %i.0, 1
  br label %for.cond1, !llvm.loop !5

for.end:                                          ; preds = %for.cond1
  br label %for.cond5

for.cond5:                                        ; preds = %for.inc11, %for.end
  %s.1 = phi i32 [ %s.0, %for.end ], [ %add10, %for.inc11 ]
  %i4.0 = phi i32 [ 0, %for.end ], [ %inc12, %for.inc11 ]
  %cmp6 = icmp slt i32 %i4.0, %k.0
  br i1 %cmp6, label %for.body7, label %for.end13

for.body7:                                        ; preds = %for.cond5
  %idxprom8 = sext i32 %i4.0 to i64
  %arrayidx9 = getelementptr inbounds i32, ptr %vla, i64 %idxprom8
  %2 = load i32, ptr %arrayidx9, align 4
  %add10 = add nsw i32 %s.1, %2
  br label %for.inc11

for.inc11:                                        ; preds = %for.body7
  %inc12 = add nsw i32 %i4.0, 1
  br label %for.cond5, !llvm.loop !7

for.end13:                                        ; preds = %for.cond5
  call void @llvm.stackrestore.p0(ptr %1)
  br label %for.inc14

for.inc14:                                        ; preds = %for.end13
  %inc15 = add nsw i32 %k.0, 1
  br label %for.cond, !llvm.loop !8

for.end16:                                        ; preds = %for.cond
  ret i32 %s.0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare ptr @llvm.stacksave.p0() #1

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.stackrestore.p0(ptr) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @tri(i32 noundef 6)
  ret i32 %call
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn }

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
