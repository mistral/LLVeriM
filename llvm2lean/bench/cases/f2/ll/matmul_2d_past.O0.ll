; ModuleID = 'll/matmul_2d_past.O0raw.ll'
source_filename = "src/matmul_2d_past.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [2 x [3 x i32]] [[3 x i32] [i32 1, i32 2, i32 3], [3 x i32] [i32 4, i32 5, i32 6]], align 16
@__const.main.b = private unnamed_addr constant [3 x [2 x i32]] [[2 x i32] [i32 1, i32 0], [2 x i32] [i32 0, i32 1], [2 x i32] [i32 1, i32 1]], align 16

; Function Attrs: noinline nounwind uwtable
define dso_local void @matmul(ptr noundef %c, ptr noundef %a, ptr noundef %b) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc20, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc21, %for.inc20 ]
  %cmp = icmp slt i32 %i.0, 2
  br i1 %cmp, label %for.body, label %for.end22

for.body:                                         ; preds = %for.cond
  br label %for.cond1

for.cond1:                                        ; preds = %for.inc17, %for.body
  %j.0 = phi i32 [ 0, %for.body ], [ %inc18, %for.inc17 ]
  %cmp2 = icmp slt i32 %j.0, 2
  br i1 %cmp2, label %for.body3, label %for.end19

for.body3:                                        ; preds = %for.cond1
  br label %for.cond4

for.cond4:                                        ; preds = %for.inc, %for.body3
  %s.0 = phi i32 [ 0, %for.body3 ], [ %add, %for.inc ]
  %k.0 = phi i32 [ 0, %for.body3 ], [ %inc, %for.inc ]
  %cmp5 = icmp slt i32 %k.0, 3
  br i1 %cmp5, label %for.body6, label %for.end

for.body6:                                        ; preds = %for.cond4
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [3 x i32], ptr %a, i64 %idxprom
  %idxprom7 = sext i32 %k.0 to i64
  %arrayidx8 = getelementptr inbounds [3 x i32], ptr %arrayidx, i64 0, i64 %idxprom7
  %0 = load i32, ptr %arrayidx8, align 4
  %idxprom9 = sext i32 %k.0 to i64
  %arrayidx10 = getelementptr inbounds [2 x i32], ptr %b, i64 %idxprom9
  %idxprom11 = sext i32 %j.0 to i64
  %arrayidx12 = getelementptr inbounds [2 x i32], ptr %arrayidx10, i64 0, i64 %idxprom11
  %1 = load i32, ptr %arrayidx12, align 4
  %mul = mul nsw i32 %0, %1
  %add = add nsw i32 %s.0, %mul
  br label %for.inc

for.inc:                                          ; preds = %for.body6
  %inc = add nsw i32 %k.0, 1
  br label %for.cond4, !llvm.loop !5

for.end:                                          ; preds = %for.cond4
  %idxprom13 = sext i32 %i.0 to i64
  %arrayidx14 = getelementptr inbounds [2 x i32], ptr %c, i64 %idxprom13
  %idxprom15 = sext i32 %j.0 to i64
  %arrayidx16 = getelementptr inbounds [2 x i32], ptr %arrayidx14, i64 0, i64 %idxprom15
  store i32 %s.0, ptr %arrayidx16, align 4
  br label %for.inc17

for.inc17:                                        ; preds = %for.end
  %inc18 = add nsw i32 %j.0, 1
  br label %for.cond1, !llvm.loop !7

for.end19:                                        ; preds = %for.cond1
  br label %for.inc20

for.inc20:                                        ; preds = %for.end19
  %inc21 = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !8

for.end22:                                        ; preds = %for.cond
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @at(ptr noundef %a, i32 noundef %i, i32 noundef %j) #0 {
entry:
  %idxprom = sext i32 %i to i64
  %arrayidx = getelementptr inbounds [3 x i32], ptr %a, i64 %idxprom
  %idxprom1 = sext i32 %j to i64
  %arrayidx2 = getelementptr inbounds [3 x i32], ptr %arrayidx, i64 0, i64 %idxprom1
  %0 = load i32, ptr %arrayidx2, align 4
  ret i32 %0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [2 x [3 x i32]], align 16
  %b = alloca [3 x [2 x i32]], align 16
  %c = alloca [2 x [2 x i32]], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %a, ptr align 16 @__const.main.a, i64 24, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %b, ptr align 16 @__const.main.b, i64 24, i1 false)
  %arraydecay = getelementptr inbounds [2 x [2 x i32]], ptr %c, i64 0, i64 0
  %arraydecay1 = getelementptr inbounds [2 x [3 x i32]], ptr %a, i64 0, i64 0
  %arraydecay2 = getelementptr inbounds [3 x [2 x i32]], ptr %b, i64 0, i64 0
  call void @matmul(ptr noundef %arraydecay, ptr noundef %arraydecay1, ptr noundef %arraydecay2)
  %arrayidx = getelementptr inbounds [2 x [2 x i32]], ptr %c, i64 0, i64 0
  %arrayidx3 = getelementptr inbounds [2 x i32], ptr %arrayidx, i64 0, i64 0
  %0 = load i32, ptr %arrayidx3, align 16
  %arrayidx4 = getelementptr inbounds [2 x [2 x i32]], ptr %c, i64 0, i64 0
  %arrayidx5 = getelementptr inbounds [2 x i32], ptr %arrayidx4, i64 0, i64 1
  %1 = load i32, ptr %arrayidx5, align 4
  %mul = mul nsw i32 2, %1
  %add = add nsw i32 %0, %mul
  %arrayidx6 = getelementptr inbounds [2 x [2 x i32]], ptr %c, i64 0, i64 1
  %arrayidx7 = getelementptr inbounds [2 x i32], ptr %arrayidx6, i64 0, i64 0
  %2 = load i32, ptr %arrayidx7, align 8
  %mul8 = mul nsw i32 3, %2
  %add9 = add nsw i32 %add, %mul8
  %arrayidx10 = getelementptr inbounds [2 x [2 x i32]], ptr %c, i64 0, i64 1
  %arrayidx11 = getelementptr inbounds [2 x i32], ptr %arrayidx10, i64 0, i64 1
  %3 = load i32, ptr %arrayidx11, align 4
  %mul12 = mul nsw i32 4, %3
  %add13 = add nsw i32 %add9, %mul12
  %arraydecay14 = getelementptr inbounds [2 x [3 x i32]], ptr %a, i64 0, i64 0
  %call = call i32 @at(ptr noundef %arraydecay14, i32 noundef 1, i32 noundef 3)
  %mul15 = mul nsw i32 10, %call
  %add16 = add nsw i32 %add13, %mul15
  ret i32 %add16
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }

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
