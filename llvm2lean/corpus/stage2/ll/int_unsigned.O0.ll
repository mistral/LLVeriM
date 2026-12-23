; ModuleID = 'll/int_unsigned.O0raw.ll'
source_filename = "src/int_unsigned.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [15 x i8] c"%u %u %llu %u\0A\00", align 1
@.str.1 = private unnamed_addr constant [9 x i8] c"%x %llx\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %add = add i32 -1, 2
  %conv = zext i8 -6 to i32
  %add1 = add nsw i32 %conv, 10
  %conv2 = trunc i32 %add1 to i8
  %sub = sub i64 0, 1
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %h.0 = phi i32 [ 0, %entry ], [ %call, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp ult i32 %i.0, 100
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %add4 = add i32 %h.0, %i.0
  %call = call i32 @mix(i32 noundef %add4)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %conv5 = zext i8 %conv2 to i32
  %call6 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %add, i32 noundef %conv5, i64 noundef %sub, i32 noundef %h.0)
  %shl = shl i32 %add, 31
  %shr = lshr i64 %sub, 3
  %call7 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %shl, i64 noundef %shr)
  %and = and i32 %h.0, 127
  ret i32 %and
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @mix(i32 noundef %x) #0 {
entry:
  %shr = lshr i32 %x, 16
  %xor = xor i32 %x, %shr
  %mul = mul i32 %xor, 2146121005
  %shr1 = lshr i32 %mul, 15
  %xor2 = xor i32 %mul, %shr1
  %mul3 = mul i32 %xor2, -2073254261
  %shr4 = lshr i32 %mul3, 16
  %xor5 = xor i32 %mul3, %shr4
  ret i32 %xor5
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
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
