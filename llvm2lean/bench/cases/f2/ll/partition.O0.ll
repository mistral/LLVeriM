; ModuleID = 'll/partition.O0raw.ll'
source_filename = "src/partition.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [7 x i32] [i32 9, i32 2, i32 7, i32 4, i32 1, i32 8, i32 3], align 16

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @partition(ptr noundef %a, i32 noundef %n, i32 noundef %pivot) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %k.0 = phi i32 [ 0, %entry ], [ %k.1, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc10, %for.inc ]
  %cmp = icmp ult i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = zext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %cmp1 = icmp slt i32 %0, %pivot
  br i1 %cmp1, label %if.then, label %if.end

if.then:                                          ; preds = %for.body
  %idxprom2 = zext i32 %i.0 to i64
  %arrayidx3 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom2
  %1 = load i32, ptr %arrayidx3, align 4
  %idxprom4 = zext i32 %k.0 to i64
  %arrayidx5 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom4
  %2 = load i32, ptr %arrayidx5, align 4
  %idxprom6 = zext i32 %i.0 to i64
  %arrayidx7 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom6
  store i32 %2, ptr %arrayidx7, align 4
  %idxprom8 = zext i32 %k.0 to i64
  %arrayidx9 = getelementptr inbounds nuw i32, ptr %a, i64 %idxprom8
  store i32 %1, ptr %arrayidx9, align 4
  %inc = add i32 %k.0, 1
  br label %if.end

if.end:                                           ; preds = %if.then, %for.body
  %k.1 = phi i32 [ %inc, %if.then ], [ %k.0, %for.body ]
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %inc10 = add i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret i32 %k.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [7 x i32], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %a, ptr align 16 @__const.main.a, i64 28, i1 false)
  %arraydecay = getelementptr inbounds [7 x i32], ptr %a, i64 0, i64 0
  %call = call i32 @partition(ptr noundef %arraydecay, i32 noundef 7, i32 noundef 5)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %ok.0 = phi i32 [ 1, %entry ], [ %and, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp ult i32 %i.0, 7
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %cmp1 = icmp ult i32 %i.0, %call
  %conv = zext i1 %cmp1 to i32
  %idxprom = zext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds nuw [7 x i32], ptr %a, i64 0, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %cmp2 = icmp slt i32 %0, 5
  %conv3 = zext i1 %cmp2 to i32
  %cmp4 = icmp eq i32 %conv, %conv3
  %conv5 = zext i1 %cmp4 to i32
  %and = and i32 %ok.0, %conv5
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  %mul = mul nsw i32 %ok.0, 100
  %mul6 = mul nsw i32 %call, 10
  %add = add nsw i32 %mul, %mul6
  %arrayidx7 = getelementptr inbounds [7 x i32], ptr %a, i64 0, i64 3
  %1 = load i32, ptr %arrayidx7, align 4
  %add8 = add nsw i32 %add, %1
  ret i32 %add8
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
