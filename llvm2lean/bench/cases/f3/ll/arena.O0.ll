; ModuleID = 'll/arena.O0raw.ll'
source_filename = "src/arena.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Arena = type { ptr, i64, i64 }

@.str = private unnamed_addr constant [25 x i8] c"aligned=%d v=%d used=%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @arena_alloc(ptr noundef %a, i64 noundef %size, i64 noundef %align) #0 {
entry:
  %base = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 0
  %0 = load ptr, ptr %base, align 8
  %off = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 1
  %1 = load i64, ptr %off, align 8
  %add.ptr = getelementptr inbounds nuw i8, ptr %0, i64 %1
  %2 = ptrtoint ptr %add.ptr to i64
  %sub = sub i64 0, %2
  %sub1 = sub i64 %align, 1
  %and = and i64 %sub, %sub1
  %off2 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 1
  %3 = load i64, ptr %off2, align 8
  %add = add i64 %3, %and
  %add3 = add i64 %add, %size
  %cap = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 2
  %4 = load i64, ptr %cap, align 8
  %cmp = icmp ugt i64 %add3, %4
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %base4 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 0
  %5 = load ptr, ptr %base4, align 8
  %off5 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 1
  %6 = load i64, ptr %off5, align 8
  %add.ptr6 = getelementptr inbounds nuw i8, ptr %5, i64 %6
  %add.ptr7 = getelementptr inbounds nuw i8, ptr %add.ptr6, i64 %and
  %add8 = add i64 %and, %size
  %off9 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 1
  %7 = load i64, ptr %off9, align 8
  %add10 = add i64 %7, %add8
  store i64 %add10, ptr %off9, align 8
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi ptr [ null, %if.then ], [ %add.ptr7, %if.end ]
  ret ptr %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca %struct.Arena, align 8
  %cap = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 2
  store i64 64, ptr %cap, align 8
  %off = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 1
  store i64 0, ptr %off, align 8
  %call = call ptr @malloc(i64 noundef 64) #4
  %base = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 0
  store ptr %call, ptr %base, align 8
  %base1 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 0
  %0 = load ptr, ptr %base1, align 8
  %tobool = icmp ne ptr %0, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  call void @abort() #5
  unreachable

if.end:                                           ; preds = %entry
  %call2 = call ptr @arena_alloc(ptr noundef %a, i64 noundef 1, i64 noundef 1)
  store i8 7, ptr %call2, align 1
  %call3 = call ptr @arena_alloc(ptr noundef %a, i64 noundef 8, i64 noundef 8)
  store double 2.500000e+00, ptr %call3, align 8
  %call4 = call ptr @arena_alloc(ptr noundef %a, i64 noundef 4, i64 noundef 4)
  store i32 40, ptr %call4, align 4
  %call5 = call ptr @arena_alloc(ptr noundef %a, i64 noundef 8, i64 noundef 8)
  store i64 1000, ptr %call5, align 8
  %1 = ptrtoint ptr %call3 to i64
  %rem = urem i64 %1, 8
  %cmp = icmp eq i64 %rem, 0
  %conv = zext i1 %cmp to i32
  %2 = ptrtoint ptr %call4 to i64
  %rem6 = urem i64 %2, 4
  %cmp7 = icmp eq i64 %rem6, 0
  %conv8 = zext i1 %cmp7 to i32
  %add = add nsw i32 %conv, %conv8
  %3 = ptrtoint ptr %call5 to i64
  %rem9 = urem i64 %3, 8
  %cmp10 = icmp eq i64 %rem9, 0
  %conv11 = zext i1 %cmp10 to i32
  %add12 = add nsw i32 %add, %conv11
  %4 = load i8, ptr %call2, align 1
  %conv13 = sext i8 %4 to i32
  %5 = load double, ptr %call3, align 8
  %mul = fmul double %5, 2.000000e+00
  %conv14 = fptosi double %mul to i32
  %add15 = add nsw i32 %conv13, %conv14
  %6 = load i32, ptr %call4, align 4
  %add16 = add nsw i32 %add15, %6
  %7 = load i64, ptr %call5, align 8
  %div = sdiv i64 %7, 100
  %conv17 = trunc i64 %div to i32
  %add18 = add nsw i32 %add16, %conv17
  %off19 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 1
  %8 = load i64, ptr %off19, align 8
  %conv20 = trunc i64 %8 to i32
  %base21 = getelementptr inbounds nuw %struct.Arena, ptr %a, i32 0, i32 0
  %9 = load ptr, ptr %base21, align 8
  call void @free(ptr noundef %9)
  %call22 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add12, i32 noundef %add18, i32 noundef %conv20)
  %add23 = add nsw i32 %add18, %add12
  ret i32 %add23
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

; Function Attrs: noreturn nounwind
declare void @abort() #2

declare void @free(ptr noundef) #3

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { allocsize(0) }
attributes #5 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
