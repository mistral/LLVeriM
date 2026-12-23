; ModuleID = 'll/cmp3way.O0raw.ll'
source_filename = "src/cmp3way.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @cmp3(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %cmp = icmp sgt i32 %a, %b
  %conv = zext i1 %cmp to i32
  %cmp1 = icmp slt i32 %a, %b
  %conv2 = zext i1 %cmp1 to i32
  %sub = sub nsw i32 %conv, %conv2
  ret i32 %sub
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @ucmp3(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %cmp = icmp ugt i32 %a, %b
  %conv = zext i1 %cmp to i32
  %cmp1 = icmp ult i32 %a, %b
  %conv2 = zext i1 %cmp1 to i32
  %sub = sub nsw i32 %conv, %conv2
  ret i32 %sub
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @cmp3(i32 noundef -2147483648, i32 noundef 2147483647)
  %call1 = call i32 @cmp3(i32 noundef 5, i32 noundef 5)
  %mul = mul nsw i32 3, %call1
  %add = add nsw i32 %call, %mul
  %call2 = call i32 @cmp3(i32 noundef 2147483647, i32 noundef -2147483648)
  %mul3 = mul nsw i32 9, %call2
  %add4 = add nsw i32 %add, %mul3
  %call5 = call i32 @ucmp3(i32 noundef -2147483648, i32 noundef 2147483647)
  %call6 = call i32 @ucmp3(i32 noundef 0, i32 noundef 1)
  %mul7 = mul nsw i32 3, %call6
  %add8 = add nsw i32 %call5, %mul7
  %call9 = call i32 @ucmp3(i32 noundef 7, i32 noundef 7)
  %mul10 = mul nsw i32 9, %call9
  %add11 = add nsw i32 %add8, %mul10
  %call12 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add4, i32 noundef %add11)
  %sub = sub nsw i32 %add4, %add11
  ret i32 %sub
}

declare i32 @printf(ptr noundef, ...) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
