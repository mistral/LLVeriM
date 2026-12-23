; ModuleID = 'll/int_conv.O0raw.ll'
source_filename = "src/int_conv.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [23 x i8] c"%d %d %d %u %lld %llu\0A\00", align 1
@.str.1 = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %conv = trunc i64 81985529216486895 to i32
  %conv1 = sext i8 -56 to i64
  %conv2 = zext i8 -1 to i64
  %conv3 = sext i8 -56 to i32
  %conv4 = zext i8 -1 to i32
  %conv5 = zext i16 -2 to i32
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %conv, i32 noundef %conv3, i32 noundef %conv4, i32 noundef %conv5, i64 noundef %conv1, i64 noundef %conv2)
  %cmp = icmp slt i32 -1, 1
  %conv6 = zext i1 %cmp to i32
  %cmp7 = icmp ult i32 -1, 1
  %conv8 = zext i1 %cmp7 to i32
  %call9 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %conv6, i32 noundef %conv8)
  %conv10 = sext i8 -56 to i32
  %xor = xor i32 %conv, %conv10
  %conv11 = zext i16 -2 to i32
  %xor12 = xor i32 %xor, %conv11
  %and = and i32 %xor12, 127
  ret i32 %and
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
