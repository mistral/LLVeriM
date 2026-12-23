; ModuleID = 'll/create_join_arg.O0nflraw.ll'
source_filename = "src/create_join_arg.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.pair = type { i32, i32 }

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %base = alloca i32, align 4
  %ret = alloca ptr, align 8
  store i32 21, ptr %base, align 4
  call void @create_thread(ptr noundef %t, ptr noundef @make, ptr noundef %base)
  %0 = load i64, ptr %t, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef %ret)
  %1 = load ptr, ptr %ret, align 8
  %a = getelementptr inbounds nuw %struct.pair, ptr %1, i32 0, i32 0
  %2 = load i32, ptr %a, align 4
  %b = getelementptr inbounds nuw %struct.pair, ptr %1, i32 0, i32 1
  %3 = load i32, ptr %b, align 4
  %call1 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %2, i32 noundef %3)
  %a2 = getelementptr inbounds nuw %struct.pair, ptr %1, i32 0, i32 0
  %4 = load i32, ptr %a2, align 4
  %b3 = getelementptr inbounds nuw %struct.pair, ptr %1, i32 0, i32 1
  %5 = load i32, ptr %b3, align 4
  %add = add nsw i32 %4, %5
  call void @free(ptr noundef %1)
  ret i32 %add
}

; Function Attrs: noinline nounwind uwtable
define internal void @create_thread(ptr noundef %t, ptr noundef %fn, ptr noundef %arg) #0 {
entry:
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef %fn, ptr noundef %arg)
  %cmp = icmp ne i32 %call, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  call void @abort() #4
  unreachable

if.end:                                           ; preds = %entry
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @make(ptr noundef %p) #0 {
entry:
  %0 = load i32, ptr %p, align 4
  %call = call ptr @malloc(i64 noundef 8) #5
  %a = getelementptr inbounds nuw %struct.pair, ptr %call, i32 0, i32 0
  store i32 %0, ptr %a, align 4
  %mul = mul nsw i32 %0, 2
  %b = getelementptr inbounds nuw %struct.pair, ptr %call, i32 0, i32 1
  store i32 %mul, ptr %b, align 4
  ret ptr %call
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

declare void @free(ptr noundef) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { noreturn nounwind }
attributes #5 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
