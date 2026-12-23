; ModuleID = 'll/results.O0raw.ll'
source_filename = "src/results.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ids = dso_local global [4 x i32] zeroinitializer, align 16
@.str = private unnamed_addr constant [16 x i8] c"thread %d: %ld\0A\00", align 1
@results = dso_local global [4 x i64] zeroinitializer, align 16
@.str.1 = private unnamed_addr constant [11 x i8] c"total %ld\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %ts = alloca [4 x i64], align 16
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 4
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [4 x i32], ptr @ids, i64 0, i64 %idxprom
  store i32 %i.0, ptr %arrayidx, align 4
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds [4 x i64], ptr %ts, i64 0, i64 %idxprom1
  %idxprom3 = sext i32 %i.0 to i64
  %arrayidx4 = getelementptr inbounds [4 x i32], ptr @ids, i64 0, i64 %idxprom3
  call void @create_thread(ptr noundef %arrayidx2, ptr noundef @work, ptr noundef %arrayidx4)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  br label %for.cond6

for.cond6:                                        ; preds = %for.inc16, %for.end
  %total.0 = phi i64 [ 0, %for.end ], [ %add, %for.inc16 ]
  %i5.0 = phi i32 [ 0, %for.end ], [ %inc17, %for.inc16 ]
  %cmp7 = icmp slt i32 %i5.0, 4
  br i1 %cmp7, label %for.body8, label %for.end18

for.body8:                                        ; preds = %for.cond6
  %idxprom9 = sext i32 %i5.0 to i64
  %arrayidx10 = getelementptr inbounds [4 x i64], ptr %ts, i64 0, i64 %idxprom9
  %0 = load i64, ptr %arrayidx10, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %idxprom11 = sext i32 %i5.0 to i64
  %arrayidx12 = getelementptr inbounds [4 x i64], ptr @results, i64 0, i64 %idxprom11
  %1 = load i64, ptr %arrayidx12, align 8
  %call13 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %i5.0, i64 noundef %1)
  %idxprom14 = sext i32 %i5.0 to i64
  %arrayidx15 = getelementptr inbounds [4 x i64], ptr @results, i64 0, i64 %idxprom14
  %2 = load i64, ptr %arrayidx15, align 8
  %add = add nsw i64 %total.0, %2
  br label %for.inc16

for.inc16:                                        ; preds = %for.body8
  %inc17 = add nsw i32 %i5.0, 1
  br label %for.cond6, !llvm.loop !7

for.end18:                                        ; preds = %for.cond6
  %call19 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i64 noundef %total.0)
  %rem = srem i64 %total.0, 256
  %conv = trunc i64 %rem to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define internal void @create_thread(ptr noundef %t, ptr noundef %fn, ptr noundef %arg) #0 {
entry:
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef %fn, ptr noundef %arg)
  %cmp = icmp ne i32 %call, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  call void @abort() #3
  unreachable

if.end:                                           ; preds = %entry
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @work(ptr noundef %p) #0 {
entry:
  %0 = load i32, ptr %p, align 4
  %mul = mul nsw i32 %0, 50
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi i64 [ 0, %entry ], [ %add4, %for.inc ]
  %k.0 = phi i32 [ %mul, %entry ], [ %inc, %for.inc ]
  %add = add nsw i32 %0, 1
  %mul1 = mul nsw i32 %add, 50
  %cmp = icmp slt i32 %k.0, %mul1
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %conv = sext i32 %k.0 to i64
  %conv2 = sext i32 %k.0 to i64
  %mul3 = mul nsw i64 %conv, %conv2
  %add4 = add nsw i64 %s.0, %mul3
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %k.0, 1
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  %idxprom = sext i32 %0 to i64
  %arrayidx = getelementptr inbounds [4 x i64], ptr @results, i64 0, i64 %idxprom
  store i64 %s.0, ptr %arrayidx, align 8
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind }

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
