; ModuleID = 'll/bitfield_race.O0raw.ll'
source_filename = "src/bitfield_race.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.S = type { i8, [3 x i8] }

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@s = dso_local global %struct.S zeroinitializer, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %x = alloca i64, align 8
  %y = alloca i64, align 8
  call void @create_thread(ptr noundef %x, ptr noundef @ta, ptr noundef null)
  call void @create_thread(ptr noundef %y, ptr noundef @tb, ptr noundef null)
  %0 = load i64, ptr %x, align 8
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %y, align 8
  %call1 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %bf.load = load i8, ptr @s, align 4
  %bf.clear = and i8 %bf.load, 15
  %bf.cast = zext i8 %bf.clear to i32
  %bf.load2 = load i8, ptr @s, align 4
  %bf.lshr = lshr i8 %bf.load2, 4
  %bf.cast3 = zext i8 %bf.lshr to i32
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %bf.cast, i32 noundef %bf.cast3)
  ret i32 0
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
define internal ptr @ta(ptr noundef %p) #0 {
entry:
  %bf.load = load i8, ptr @s, align 4
  %bf.clear = and i8 %bf.load, -16
  %bf.set = or i8 %bf.clear, 1
  store i8 %bf.set, ptr @s, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @tb(ptr noundef %p) #0 {
entry:
  %bf.load = load i8, ptr @s, align 4
  %bf.clear = and i8 %bf.load, 15
  %bf.set = or i8 %bf.clear, 32
  store i8 %bf.set, ptr @s, align 4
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
