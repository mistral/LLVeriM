; ModuleID = 'll/func_ptrs.O0raw.ll'
source_filename = "src/func_ptrs.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.ops = private unnamed_addr constant [3 x ptr] [ptr @add, ptr @sub, ptr @mul], align 16
@__const.main.xs = private unnamed_addr constant [5 x i32] [i32 3, i32 1, i32 4, i32 1, i32 5], align 16
@.str = private unnamed_addr constant [27 x i8] c"%d %d %d | %d %d %d %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %ops = alloca [3 x ptr], align 16
  %xs = alloca [5 x i32], align 16
  %r = alloca [3 x i32], align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %ops, ptr align 16 @__const.main.ops, i64 24, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %xs, ptr align 16 @__const.main.xs, i64 20, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 3
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %arraydecay = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 0
  %add = add nsw i32 %i.0, 1
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [3 x ptr], ptr %ops, i64 0, i64 %idxprom
  %0 = load ptr, ptr %arrayidx, align 8
  %call = call i32 @fold(ptr noundef %arraydecay, i32 noundef 5, i32 noundef %add, ptr noundef %0)
  %idxprom1 = sext i32 %i.0 to i64
  %arrayidx2 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 %idxprom1
  store i32 %call, ptr %arrayidx2, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %arraydecay3 = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 0
  call void @sort_with(ptr noundef %arraydecay3, i32 noundef 5, ptr noundef @desc)
  %arrayidx4 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 0
  %1 = load i32, ptr %arrayidx4, align 4
  %arrayidx5 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 1
  %2 = load i32, ptr %arrayidx5, align 4
  %arrayidx6 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 2
  %3 = load i32, ptr %arrayidx6, align 4
  %arrayidx7 = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 0
  %4 = load i32, ptr %arrayidx7, align 16
  %arrayidx8 = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 1
  %5 = load i32, ptr %arrayidx8, align 4
  %arrayidx9 = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 2
  %6 = load i32, ptr %arrayidx9, align 8
  %arrayidx10 = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 3
  %7 = load i32, ptr %arrayidx10, align 4
  %arrayidx11 = getelementptr inbounds [5 x i32], ptr %xs, i64 0, i64 4
  %8 = load i32, ptr %arrayidx11, align 16
  %call12 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %1, i32 noundef %2, i32 noundef %3, i32 noundef %4, i32 noundef %5, i32 noundef %6, i32 noundef %7, i32 noundef %8)
  %arrayidx13 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 0
  %9 = load i32, ptr %arrayidx13, align 4
  %arrayidx14 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 1
  %10 = load i32, ptr %arrayidx14, align 4
  %add15 = add nsw i32 %9, %10
  %arrayidx16 = getelementptr inbounds [3 x i32], ptr %r, i64 0, i64 2
  %11 = load i32, ptr %arrayidx16, align 4
  %add17 = add nsw i32 %add15, %11
  %and = and i32 %add17, 127
  ret i32 %and
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @add(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %add = add nsw i32 %a, %b
  ret i32 %add
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @sub(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %sub = sub nsw i32 %a, %b
  ret i32 %sub
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @mul(i32 noundef %a, i32 noundef %b) #0 {
entry:
  %mul = mul nsw i32 %a, %b
  ret i32 %mul
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: noinline nounwind uwtable
define internal i32 @fold(ptr noundef %xs, i32 noundef %n, i32 noundef %init, ptr noundef %f) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %init.addr.0 = phi i32 [ %init, %entry ], [ %call, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %xs, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4
  %call = call i32 %f(i32 noundef %init.addr.0, i32 noundef %0)
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret i32 %init.addr.0
}

; Function Attrs: noinline nounwind uwtable
define internal void @sort_with(ptr noundef %a, i32 noundef %n, ptr noundef %cmp) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc16, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc17, %for.inc16 ]
  %cmp1 = icmp slt i32 %i.0, %n
  br i1 %cmp1, label %for.body, label %for.end18

for.body:                                         ; preds = %for.cond
  %add = add nsw i32 %i.0, 1
  br label %for.cond2

for.cond2:                                        ; preds = %for.inc, %for.body
  %j.0 = phi i32 [ %add, %for.body ], [ %inc, %for.inc ]
  %cmp3 = icmp slt i32 %j.0, %n
  br i1 %cmp3, label %for.body4, label %for.end

for.body4:                                        ; preds = %for.cond2
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %a, i64 %idxprom
  %idxprom5 = sext i32 %j.0 to i64
  %arrayidx6 = getelementptr inbounds i32, ptr %a, i64 %idxprom5
  %call = call i32 %cmp(ptr noundef %arrayidx, ptr noundef %arrayidx6)
  %cmp7 = icmp sgt i32 %call, 0
  br i1 %cmp7, label %if.then, label %if.end

if.then:                                          ; preds = %for.body4
  %idxprom8 = sext i32 %i.0 to i64
  %arrayidx9 = getelementptr inbounds i32, ptr %a, i64 %idxprom8
  %0 = load i32, ptr %arrayidx9, align 4
  %idxprom10 = sext i32 %j.0 to i64
  %arrayidx11 = getelementptr inbounds i32, ptr %a, i64 %idxprom10
  %1 = load i32, ptr %arrayidx11, align 4
  %idxprom12 = sext i32 %i.0 to i64
  %arrayidx13 = getelementptr inbounds i32, ptr %a, i64 %idxprom12
  store i32 %1, ptr %arrayidx13, align 4
  %idxprom14 = sext i32 %j.0 to i64
  %arrayidx15 = getelementptr inbounds i32, ptr %a, i64 %idxprom14
  store i32 %0, ptr %arrayidx15, align 4
  br label %if.end

if.end:                                           ; preds = %if.then, %for.body4
  br label %for.inc

for.inc:                                          ; preds = %if.end
  %inc = add nsw i32 %j.0, 1
  br label %for.cond2, !llvm.loop !8

for.end:                                          ; preds = %for.cond2
  br label %for.inc16

for.inc16:                                        ; preds = %for.end
  %inc17 = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !9

for.end18:                                        ; preds = %for.cond
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal i32 @desc(ptr noundef %x, ptr noundef %y) #0 {
entry:
  %0 = load i32, ptr %y, align 4
  %1 = load i32, ptr %x, align 4
  %sub = sub nsw i32 %0, %1
  ret i32 %sub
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
!9 = distinct !{!9, !6}
