; ModuleID = 'll/peterson_ra.O0raw.ll'
source_filename = "src/peterson_ra.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag0 = dso_local global i32 0, align 4
@turn = dso_local global i32 0, align 4
@flag1 = dso_local global i32 0, align 4
@count = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @p0(ptr noundef %a) #0 {
entry:
  store atomic i32 1, ptr @flag0 release, align 4
  store atomic i32 1, ptr @turn release, align 4
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag1 acquire, align 4
  %tobool = icmp ne i32 %0, 0
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %1 = load atomic i32, ptr @turn acquire, align 4
  %cmp = icmp eq i32 %1, 1
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %2 = phi i1 [ false, %while.cond ], [ %cmp, %land.rhs ]
  br i1 %2, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %land.end
  %3 = load i32, ptr @count, align 4
  %inc = add nsw i32 %3, 1
  store i32 %inc, ptr @count, align 4
  store atomic i32 0, ptr @flag0 release, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @p1(ptr noundef %a) #0 {
entry:
  store atomic i32 1, ptr @flag1 release, align 4
  store atomic i32 0, ptr @turn release, align 4
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag0 acquire, align 4
  %tobool = icmp ne i32 %0, 0
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %1 = load atomic i32, ptr @turn acquire, align 4
  %cmp = icmp eq i32 %1, 0
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %2 = phi i1 [ false, %while.cond ], [ %cmp, %land.rhs ]
  br i1 %2, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %land.end
  %3 = load i32, ptr @count, align 4
  %inc = add nsw i32 %3, 1
  store i32 %inc, ptr @count, align 4
  store atomic i32 0, ptr @flag1 release, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @p0, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @p1, ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @count, align 4
  ret i32 %2
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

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
