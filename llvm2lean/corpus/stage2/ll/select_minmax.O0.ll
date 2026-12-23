; ModuleID = 'll/select_minmax.O0raw.ll'
source_filename = "src/select_minmax.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.xs = private unnamed_addr constant [7 x i32] [i32 -50, i32 -3, i32 0, i32 7, i32 99, i32 1000, i32 -2147483647], align 16
@.str = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %xs = alloca [7 x i32], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %xs, ptr align 16 @__const.main.xs, i64 28, i1 false)
  %arrayidx = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 0
  %0 = load i32, ptr %arrayidx, align 16
  %arrayidx1 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 0
  %1 = load i32, ptr %arrayidx1, align 16
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %mx.0 = phi i32 [ %1, %entry ], [ %cond20, %for.inc ]
  %mn.0 = phi i32 [ %0, %entry ], [ %cond, %for.inc ]
  %acc.0 = phi i32 [ 0, %entry ], [ %add6, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 7
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 %idxprom
  %2 = load i32, ptr %arrayidx2, align 4
  %call = call i32 @clamp(i32 noundef %2, i32 noundef -10, i32 noundef 100)
  %idxprom3 = sext i32 %i.0 to i64
  %arrayidx4 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 %idxprom3
  %3 = load i32, ptr %arrayidx4, align 4
  %call5 = call i32 @iabs(i32 noundef %3)
  %rem = srem i32 %call5, 97
  %add = add nsw i32 %call, %rem
  %add6 = add nsw i32 %acc.0, %add
  %idxprom7 = sext i32 %i.0 to i64
  %arrayidx8 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 %idxprom7
  %4 = load i32, ptr %arrayidx8, align 4
  %cmp9 = icmp slt i32 %4, %mn.0
  br i1 %cmp9, label %cond.true, label %cond.false

cond.true:                                        ; preds = %for.body
  %idxprom10 = sext i32 %i.0 to i64
  %arrayidx11 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 %idxprom10
  %5 = load i32, ptr %arrayidx11, align 4
  br label %cond.end

cond.false:                                       ; preds = %for.body
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %5, %cond.true ], [ %mn.0, %cond.false ]
  %idxprom12 = sext i32 %i.0 to i64
  %arrayidx13 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 %idxprom12
  %6 = load i32, ptr %arrayidx13, align 4
  %cmp14 = icmp sgt i32 %6, %mx.0
  br i1 %cmp14, label %cond.true15, label %cond.false18

cond.true15:                                      ; preds = %cond.end
  %idxprom16 = sext i32 %i.0 to i64
  %arrayidx17 = getelementptr inbounds [7 x i32], ptr %xs, i64 0, i64 %idxprom16
  %7 = load i32, ptr %arrayidx17, align 4
  br label %cond.end19

cond.false18:                                     ; preds = %cond.end
  br label %cond.end19

cond.end19:                                       ; preds = %cond.false18, %cond.true15
  %cond20 = phi i32 [ %7, %cond.true15 ], [ %mx.0, %cond.false18 ]
  br label %for.inc

for.inc:                                          ; preds = %cond.end19
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %call21 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %acc.0, i32 noundef %mn.0, i32 noundef %mx.0)
  %and = and i32 %acc.0, 127
  ret i32 %and
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define internal i32 @clamp(i32 noundef %x, i32 noundef %lo, i32 noundef %hi) #0 {
entry:
  %cmp = icmp slt i32 %x, %lo
  br i1 %cmp, label %cond.true, label %cond.false

cond.true:                                        ; preds = %entry
  br label %cond.end4

cond.false:                                       ; preds = %entry
  %cmp1 = icmp sgt i32 %x, %hi
  br i1 %cmp1, label %cond.true2, label %cond.false3

cond.true2:                                       ; preds = %cond.false
  br label %cond.end

cond.false3:                                      ; preds = %cond.false
  br label %cond.end

cond.end:                                         ; preds = %cond.false3, %cond.true2
  %cond = phi i32 [ %hi, %cond.true2 ], [ %x, %cond.false3 ]
  br label %cond.end4

cond.end4:                                        ; preds = %cond.end, %cond.true
  %cond5 = phi i32 [ %lo, %cond.true ], [ %cond, %cond.end ]
  ret i32 %cond5
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @iabs(i32 noundef %x) #0 {
entry:
  %cmp = icmp slt i32 %x, 0
  br i1 %cmp, label %cond.true, label %cond.false

cond.true:                                        ; preds = %entry
  %sub = sub nsw i32 0, %x
  br label %cond.end

cond.false:                                       ; preds = %entry
  br label %cond.end

cond.end:                                         ; preds = %cond.false, %cond.true
  %cond = phi i32 [ %sub, %cond.true ], [ %x, %cond.false ]
  ret i32 %cond
}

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
