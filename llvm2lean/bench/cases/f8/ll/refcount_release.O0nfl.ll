; ModuleID = 'll/refcount_release.O0nflraw.ll'
source_filename = "src/refcount_release.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.obj = type { i32, i32, i32 }

@o = dso_local global ptr null, align 8
@result = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t0(ptr noundef %x) #0 {
entry:
  %0 = load ptr, ptr @o, align 8
  %a = getelementptr inbounds nuw %struct.obj, ptr %0, i32 0, i32 0
  store i32 1, ptr %a, align 4
  call void @drop()
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal void @drop() #0 {
entry:
  %0 = load ptr, ptr @o, align 8
  %rc = getelementptr inbounds nuw %struct.obj, ptr %0, i32 0, i32 2
  %1 = atomicrmw sub ptr %rc, i32 1 release, align 4
  %cmp = icmp eq i32 %1, 1
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  fence acquire
  %2 = load ptr, ptr @o, align 8
  %a = getelementptr inbounds nuw %struct.obj, ptr %2, i32 0, i32 0
  %3 = load i32, ptr %a, align 4
  %4 = load ptr, ptr @o, align 8
  %b = getelementptr inbounds nuw %struct.obj, ptr %4, i32 0, i32 1
  %5 = load i32, ptr %b, align 4
  %add = add nsw i32 %3, %5
  store i32 %add, ptr @result, align 4
  %6 = load ptr, ptr @o, align 8
  call void @free(ptr noundef %6)
  br label %if.end

if.end:                                           ; preds = %if.then, %entry
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @t1(ptr noundef %x) #0 {
entry:
  %0 = load ptr, ptr @o, align 8
  %b = getelementptr inbounds nuw %struct.obj, ptr %0, i32 0, i32 1
  store i32 2, ptr %b, align 4
  call void @drop()
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a1 = alloca i64, align 8
  %b2 = alloca i64, align 8
  %call = call ptr @malloc(i64 noundef 12) #3
  store ptr %call, ptr @o, align 8
  %0 = load ptr, ptr @o, align 8
  %a = getelementptr inbounds nuw %struct.obj, ptr %0, i32 0, i32 0
  store i32 0, ptr %a, align 4
  %1 = load ptr, ptr @o, align 8
  %b = getelementptr inbounds nuw %struct.obj, ptr %1, i32 0, i32 1
  store i32 0, ptr %b, align 4
  %2 = load ptr, ptr @o, align 8
  %rc = getelementptr inbounds nuw %struct.obj, ptr %2, i32 0, i32 2
  store i32 2, ptr %rc, align 4
  %call3 = call i32 @pthread_create(ptr noundef %a1, ptr noundef null, ptr noundef @t0, ptr noundef null)
  %call4 = call i32 @pthread_create(ptr noundef %b2, ptr noundef null, ptr noundef @t1, ptr noundef null)
  %3 = load i64, ptr %a1, align 8
  %call5 = call i32 @pthread_join(i64 noundef %3, ptr noundef null)
  %4 = load i64, ptr %b2, align 8
  %call6 = call i32 @pthread_join(i64 noundef %4, ptr noundef null)
  %5 = load i32, ptr @result, align 4
  ret i32 %5
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

declare void @free(ptr noundef) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
