; ModuleID = 'll/int128.O0raw.ll'
source_filename = "src/int128.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [13 x i8] c"%llx%016llx\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %mul = mul i128 -18446744073709551325, 281474976710656
  call void @print_u128(i128 noundef %mul)
  %div = udiv i128 -18446744073709551325, 7
  call void @print_u128(i128 noundef %div)
  %rem = urem i128 -18446744073709551325, 1000003
  call void @print_u128(i128 noundef %rem)
  %cmp = icmp slt i128 -1267650600228229401496703205376, 0
  %conv = zext i1 %cmp to i32
  %shr = ashr i128 -1267650600228229401496703205376, 98
  %conv1 = trunc i128 %shr to i32
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %conv, i32 noundef %conv1)
  %rem2 = urem i128 -18446744073709551325, 127
  %conv3 = trunc i128 %rem2 to i32
  ret i32 %conv3
}

; Function Attrs: noinline nounwind uwtable
define internal void @print_u128(i128 noundef %x) #0 {
entry:
  %shr = lshr i128 %x, 64
  %conv = trunc i128 %shr to i64
  %conv1 = trunc i128 %x to i64
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i64 noundef %conv, i64 noundef %conv1)
  ret void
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
