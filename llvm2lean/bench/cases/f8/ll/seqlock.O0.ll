; ModuleID = 'll/seqlock.O0raw.ll'
source_filename = "src/seqlock.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@seq = dso_local global i32 0, align 4
@d0 = dso_local global i32 0, align 4
@d1 = dso_local global i32 0, align 4
@ra = dso_local global i32 0, align 4
@rb = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @writer(ptr noundef %a) #0 {
entry:
  %0 = load atomic i32, ptr @seq monotonic, align 4
  %add = add nsw i32 %0, 1
  store atomic i32 %add, ptr @seq monotonic, align 4
  fence release
  store atomic i32 1, ptr @d0 monotonic, align 4
  store atomic i32 1, ptr @d1 monotonic, align 4
  %add4 = add nsw i32 %0, 2
  store atomic i32 %add4, ptr @seq release, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @reader(ptr noundef %a) #0 {
entry:
  br label %do.body

do.body:                                          ; preds = %lor.end, %entry
  %0 = load atomic i32, ptr @seq acquire, align 4
  %1 = load atomic i32, ptr @d0 monotonic, align 4
  %2 = load atomic i32, ptr @d1 monotonic, align 4
  fence acquire
  %3 = load atomic i32, ptr @seq monotonic, align 4
  br label %do.cond

do.cond:                                          ; preds = %do.body
  %and = and i32 %0, 1
  %tobool = icmp ne i32 %and, 0
  br i1 %tobool, label %lor.end, label %lor.rhs

lor.rhs:                                          ; preds = %do.cond
  %cmp = icmp ne i32 %0, %3
  br label %lor.end

lor.end:                                          ; preds = %lor.rhs, %do.cond
  %4 = phi i1 [ true, %do.cond ], [ %cmp, %lor.rhs ]
  br i1 %4, label %do.body, label %do.end, !llvm.loop !5

do.end:                                           ; preds = %lor.end
  store i32 %1, ptr @ra, align 4
  store i32 %2, ptr @rb, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @writer, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @reader, ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @ra, align 4
  %3 = load i32, ptr @rb, align 4
  %mul = mul nsw i32 2, %3
  %add = add nsw i32 %2, %mul
  ret i32 %add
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
