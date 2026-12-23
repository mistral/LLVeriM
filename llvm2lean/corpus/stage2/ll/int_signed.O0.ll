; ModuleID = 'll/int_signed.O0raw.ll'
source_filename = "src/int_signed.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.v = private unnamed_addr constant [8 x i32] [i32 7, i32 -7, i32 13, i32 -13, i32 1, i32 -1, i32 2147483647, i32 -2147483648], align 16
@__const.main.d = private unnamed_addr constant [8 x i32] [i32 2, i32 3, i32 -2, i32 -3, i32 5, i32 -5, i32 7, i32 9], align 16
@.str = private unnamed_addr constant [14 x i8] c"%d/%d=%d r%d\0A\00", align 1
@.str.1 = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %v = alloca [8 x i32], align 16
  %d = alloca [8 x i32], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %v, ptr align 16 @__const.main.v, i64 32, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 @__const.main.d, i64 32, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %acc.0 = phi i32 [ 0, %entry ], [ %add11, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 8
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [8 x i32], ptr %v, i64 0, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds [8 x i32], ptr %d, i64 0, i64 %idxprom1
  %1 = load i32, ptr %arrayidx2, align 4
  %div = sdiv i32 %0, %1
  %idxprom3 = sext i32 %i.0 to i64
  %arrayidx4 = getelementptr inbounds [8 x i32], ptr %v, i64 0, i64 %idxprom3
  %2 = load i32, ptr %arrayidx4, align 4
  %idxprom5 = sext i32 %i.0 to i64
  %arrayidx6 = getelementptr inbounds [8 x i32], ptr %d, i64 0, i64 %idxprom5
  %3 = load i32, ptr %arrayidx6, align 4
  %rem = srem i32 %2, %3
  %idxprom7 = sext i32 %i.0 to i64
  %arrayidx8 = getelementptr inbounds [8 x i32], ptr %v, i64 0, i64 %idxprom7
  %4 = load i32, ptr %arrayidx8, align 4
  %idxprom9 = sext i32 %i.0 to i64
  %arrayidx10 = getelementptr inbounds [8 x i32], ptr %d, i64 0, i64 %idxprom9
  %5 = load i32, ptr %arrayidx10, align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %4, i32 noundef %5, i32 noundef %div, i32 noundef %rem)
  %mul = mul i32 %acc.0, 31
  %add = add i32 %mul, %div
  %add11 = add i32 %add, %rem
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %call12 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef -5, i32 noundef -4)
  %and = and i32 %acc.0, 127
  ret i32 %and
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
