; ModuleID = 'll/switch.O0raw.ll'
source_filename = "src/switch.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.keys = private unnamed_addr constant [6 x i32] [i32 -100, i32 7, i32 1000, i32 65536, i32 99999, i32 3], align 16
@.str = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %keys = alloca [6 x i32], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %keys, ptr align 16 @__const.main.keys, i64 24, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ -1, %entry ], [ %inc, %for.inc ]
  %acc.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %cmp = icmp slt i32 %i.0, 7
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %call = call i32 @dense(i32 noundef %i.0)
  %add = add nsw i32 %acc.0, %call
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  br label %for.cond2

for.cond2:                                        ; preds = %for.inc8, %for.end
  %i1.0 = phi i32 [ 0, %for.end ], [ %inc9, %for.inc8 ]
  %acc.1 = phi i32 [ %acc.0, %for.end ], [ %add7, %for.inc8 ]
  %cmp3 = icmp slt i32 %i1.0, 6
  br i1 %cmp3, label %for.body4, label %for.end10

for.body4:                                        ; preds = %for.cond2
  %idxprom = sext i32 %i1.0 to i64
  %arrayidx = getelementptr inbounds [6 x i32], ptr %keys, i64 0, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %call5 = call i32 @sparse(i32 noundef %0)
  %add6 = add nsw i32 %i1.0, 1
  %mul = mul nsw i32 %call5, %add6
  %add7 = add nsw i32 %acc.1, %mul
  br label %for.inc8

for.inc8:                                         ; preds = %for.body4
  %inc9 = add nsw i32 %i1.0, 1
  br label %for.cond2, !llvm.loop !7

for.end10:                                        ; preds = %for.cond2
  br label %for.cond12

for.cond12:                                       ; preds = %for.inc17, %for.end10
  %acc.2 = phi i32 [ %acc.1, %for.end10 ], [ %add16, %for.inc17 ]
  %i11.0 = phi i32 [ 0, %for.end10 ], [ %inc18, %for.inc17 ]
  %cmp13 = icmp slt i32 %i11.0, 8
  br i1 %cmp13, label %for.body14, label %for.end19

for.body14:                                       ; preds = %for.cond12
  %call15 = call i32 @fallthrough(i32 noundef %i11.0)
  %add16 = add nsw i32 %acc.2, %call15
  br label %for.inc17

for.inc17:                                        ; preds = %for.body14
  %inc18 = add nsw i32 %i11.0, 1
  br label %for.cond12, !llvm.loop !8

for.end19:                                        ; preds = %for.cond12
  %call20 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %acc.2)
  %and = and i32 %acc.2, 127
  ret i32 %and
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define internal i32 @dense(i32 noundef %x) #0 {
entry:
  switch i32 %x, label %sw.default [
    i32 0, label %sw.bb
    i32 1, label %sw.bb1
    i32 2, label %sw.bb2
    i32 3, label %sw.bb3
    i32 4, label %sw.bb4
    i32 5, label %sw.bb5
  ]

sw.bb:                                            ; preds = %entry
  br label %return

sw.bb1:                                           ; preds = %entry
  br label %return

sw.bb2:                                           ; preds = %entry
  br label %return

sw.bb3:                                           ; preds = %entry
  br label %return

sw.bb4:                                           ; preds = %entry
  br label %return

sw.bb5:                                           ; preds = %entry
  br label %return

sw.default:                                       ; preds = %entry
  br label %return

return:                                           ; preds = %sw.default, %sw.bb5, %sw.bb4, %sw.bb3, %sw.bb2, %sw.bb1, %sw.bb
  %retval.0 = phi i32 [ -1, %sw.default ], [ 11, %sw.bb ], [ 22, %sw.bb1 ], [ 33, %sw.bb2 ], [ 44, %sw.bb3 ], [ 55, %sw.bb4 ], [ 66, %sw.bb5 ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @sparse(i32 noundef %x) #0 {
entry:
  switch i32 %x, label %sw.default [
    i32 -100, label %sw.bb
    i32 7, label %sw.bb1
    i32 1000, label %sw.bb2
    i32 65536, label %sw.bb3
    i32 99999, label %sw.bb4
  ]

sw.bb:                                            ; preds = %entry
  br label %return

sw.bb1:                                           ; preds = %entry
  br label %return

sw.bb2:                                           ; preds = %entry
  br label %return

sw.bb3:                                           ; preds = %entry
  br label %return

sw.bb4:                                           ; preds = %entry
  br label %return

sw.default:                                       ; preds = %entry
  br label %return

return:                                           ; preds = %sw.default, %sw.bb4, %sw.bb3, %sw.bb2, %sw.bb1, %sw.bb
  %retval.0 = phi i32 [ 0, %sw.default ], [ 1, %sw.bb ], [ 2, %sw.bb1 ], [ 3, %sw.bb2 ], [ 4, %sw.bb3 ], [ 5, %sw.bb4 ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @fallthrough(i32 noundef %x) #0 {
entry:
  %and = and i32 %x, 3
  switch i32 %and, label %sw.default [
    i32 0, label %sw.bb
    i32 1, label %sw.bb1
    i32 2, label %sw.bb3
  ]

sw.bb:                                            ; preds = %entry
  %add = add nsw i32 0, 1
  br label %sw.bb1

sw.bb1:                                           ; preds = %sw.bb, %entry
  %r.1 = phi i32 [ %add, %sw.bb ], [ 0, %entry ]
  %add2 = add nsw i32 %r.1, 10
  br label %sw.epilog

sw.bb3:                                           ; preds = %entry
  %add4 = add nsw i32 0, 100
  br label %sw.default

sw.default:                                       ; preds = %sw.bb3, %entry
  %r.0 = phi i32 [ 0, %entry ], [ %add4, %sw.bb3 ]
  %add5 = add nsw i32 %r.0, 1000
  br label %sw.epilog

sw.epilog:                                        ; preds = %sw.default, %sw.bb1
  %r.2 = phi i32 [ %add5, %sw.default ], [ %add2, %sw.bb1 ]
  ret i32 %r.2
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
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
