; ModuleID = 'll/treiber_stack.O0raw.ll'
source_filename = "src/treiber_stack.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.node = type { i32, ptr }

@s0 = dso_local global i32 0, align 4
@s1 = dso_local global i32 0, align 4
@top = dso_local global ptr null, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t0(ptr noundef %a) #0 {
entry:
  %call = call ptr @pop()
  %tobool = icmp ne ptr %call, null
  br i1 %tobool, label %cond.true, label %cond.false

cond.true:                                        ; preds = %entry
  %v = getelementptr inbounds nuw %struct.node, ptr %call, i32 0, i32 0
  %0 = load i32, ptr %v, align 8
  br label %cond.end

cond.false:                                       ; preds = %entry
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %0, %cond.true ], [ 0, %cond.false ]
  store i32 %cond, ptr @s0, align 4
  %call1 = call ptr @mk(i32 noundef 3)
  call void @push(ptr noundef %call1)
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @pop() #0 {
entry:
  %0 = load atomic ptr, ptr @top acquire, align 8
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %old.0 = phi ptr [ %0, %entry ], [ %old.1, %while.body ]
  %tobool = icmp ne ptr %old.0, null
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %next = getelementptr inbounds nuw %struct.node, ptr %old.0, i32 0, i32 1
  %1 = load ptr, ptr %next, align 8
  %2 = cmpxchg weak ptr @top, ptr %old.0, ptr %1 acquire acquire, align 8
  %3 = extractvalue { ptr, i1 } %2, 0
  %4 = extractvalue { ptr, i1 } %2, 1
  br i1 %4, label %cmpxchg.continue, label %cmpxchg.store_expected

cmpxchg.store_expected:                           ; preds = %land.rhs
  br label %cmpxchg.continue

cmpxchg.continue:                                 ; preds = %cmpxchg.store_expected, %land.rhs
  %old.2 = phi ptr [ %old.0, %land.rhs ], [ %3, %cmpxchg.store_expected ]
  %storedv = zext i1 %4 to i8
  %loadedv = icmp ne i8 %storedv, 0
  %lnot = xor i1 %loadedv, true
  br label %land.end

land.end:                                         ; preds = %cmpxchg.continue, %while.cond
  %old.1 = phi ptr [ %old.2, %cmpxchg.continue ], [ %old.0, %while.cond ]
  %5 = phi i1 [ false, %while.cond ], [ %lnot, %cmpxchg.continue ]
  br i1 %5, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %land.end
  ret ptr %old.1
}

; Function Attrs: noinline nounwind uwtable
define internal void @push(ptr noundef %n) #0 {
entry:
  %0 = load atomic ptr, ptr @top monotonic, align 8
  br label %do.body

do.body:                                          ; preds = %cmpxchg.continue, %entry
  %old.0 = phi ptr [ %0, %entry ], [ %old.1, %cmpxchg.continue ]
  %next = getelementptr inbounds nuw %struct.node, ptr %n, i32 0, i32 1
  store ptr %old.0, ptr %next, align 8
  br label %do.cond

do.cond:                                          ; preds = %do.body
  %1 = cmpxchg weak ptr @top, ptr %old.0, ptr %n release monotonic, align 8
  %2 = extractvalue { ptr, i1 } %1, 0
  %3 = extractvalue { ptr, i1 } %1, 1
  br i1 %3, label %cmpxchg.continue, label %cmpxchg.store_expected

cmpxchg.store_expected:                           ; preds = %do.cond
  br label %cmpxchg.continue

cmpxchg.continue:                                 ; preds = %cmpxchg.store_expected, %do.cond
  %old.1 = phi ptr [ %old.0, %do.cond ], [ %2, %cmpxchg.store_expected ]
  %storedv = zext i1 %3 to i8
  %loadedv = icmp ne i8 %storedv, 0
  %lnot = xor i1 %loadedv, true
  br i1 %lnot, label %do.body, label %do.end, !llvm.loop !7

do.end:                                           ; preds = %cmpxchg.continue
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @mk(i32 noundef %v) #0 {
entry:
  %call = call ptr @malloc(i64 noundef 16) #3
  %v1 = getelementptr inbounds nuw %struct.node, ptr %call, i32 0, i32 0
  store i32 %v, ptr %v1, align 8
  %next = getelementptr inbounds nuw %struct.node, ptr %call, i32 0, i32 1
  store ptr null, ptr %next, align 8
  ret ptr %call
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t1(ptr noundef %a) #0 {
entry:
  %call = call ptr @pop()
  %tobool = icmp ne ptr %call, null
  br i1 %tobool, label %cond.true, label %cond.false

cond.true:                                        ; preds = %entry
  %v = getelementptr inbounds nuw %struct.node, ptr %call, i32 0, i32 0
  %0 = load i32, ptr %v, align 8
  br label %cond.end

cond.false:                                       ; preds = %entry
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %0, %cond.true ], [ 0, %cond.false ]
  store i32 %cond, ptr @s1, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call ptr @mk(i32 noundef 1)
  call void @push(ptr noundef %call)
  %call1 = call ptr @mk(i32 noundef 2)
  call void @push(ptr noundef %call1)
  %call2 = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @t0, ptr noundef null)
  %call3 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @t1, ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call4 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call5 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @s0, align 4
  %3 = load i32, ptr @s1, align 4
  %add = add nsw i32 %2, %3
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %sum.0 = phi i32 [ %add, %entry ], [ %add7, %while.body ]
  %call6 = call ptr @pop()
  %tobool = icmp ne ptr %call6, null
  br i1 %tobool, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %v = getelementptr inbounds nuw %struct.node, ptr %call6, i32 0, i32 0
  %4 = load i32, ptr %v, align 8
  %add7 = add nsw i32 %sum.0, %4
  br label %while.cond, !llvm.loop !8

while.end:                                        ; preds = %while.cond
  ret i32 %sum.0
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { allocsize(0) }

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
