; ModuleID = 'll/checked_mul_u.O0raw.ll'
source_filename = "src/checked_mul_u.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [25 x i8] c"%d %d %d %d %d %d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @checked_mul(i32 noundef %a, i32 noundef %b, ptr noundef %out) #0 {
entry:
  %0 = call { i32, i1 } @llvm.umul.with.overflow.i32(i32 %a, i32 %b)
  %1 = extractvalue { i32, i1 } %0, 1
  %2 = extractvalue { i32, i1 } %0, 0
  %conv = zext i1 %1 to i32
  store i32 %2, ptr %out, align 4
  ret i32 %conv
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %r1 = alloca i32, align 4
  %r2 = alloca i32, align 4
  %r3 = alloca i32, align 4
  %r4 = alloca i32, align 4
  %call = call i32 @checked_mul(i32 noundef 1000, i32 noundef 1000, ptr noundef %r1)
  %call1 = call i32 @checked_mul(i32 noundef 46341, i32 noundef 46341, ptr noundef %r2)
  %call2 = call i32 @checked_mul(i32 noundef -2147483648, i32 noundef -1, ptr noundef %r3)
  %call3 = call i32 @checked_mul(i32 noundef -46340, i32 noundef 46341, ptr noundef %r4)
  %0 = load i32, ptr %r1, align 4
  %1 = load i32, ptr %r2, align 4
  %2 = load i32, ptr %r3, align 4
  %3 = load i32, ptr %r4, align 4
  %call4 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %0, i32 noundef %call1, i32 noundef %1, i32 noundef %call2, i32 noundef %2, i32 noundef %call3, i32 noundef %3)
  %mul = mul nsw i32 2, %call1
  %add = add nsw i32 %call, %mul
  %mul5 = mul nsw i32 4, %call2
  %add6 = add nsw i32 %add, %mul5
  %mul7 = mul nsw i32 8, %call3
  %add8 = add nsw i32 %add6, %mul7
  ret i32 %add8
}

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
