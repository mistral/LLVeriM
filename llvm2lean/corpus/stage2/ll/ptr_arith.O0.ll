; ModuleID = 'll/ptr_arith.O0raw.ll'
source_filename = "src/ptr_arith.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.anon = type { i32, [3 x i32] }

@__const.main.st = private unnamed_addr constant %struct.anon { i32 1, [3 x i32] [i32 2, i32 3, i32 4] }, align 4
@.str = private unnamed_addr constant [21 x i8] c"%d %ld %d %d %ld %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [10 x i32], align 16
  %st = alloca %struct.anon, align 4
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 10
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %i.0, %i.0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 %idxprom
  store i32 %mul, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %arraydecay = getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 0
  %arraydecay1 = getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 0
  %add.ptr = getelementptr inbounds i32, ptr %arraydecay1, i64 10
  br label %while.cond

while.cond:                                       ; preds = %while.body, %for.end
  %p.0 = phi ptr [ %arraydecay, %for.end ], [ %incdec.ptr, %while.body ]
  %sum.0 = phi i32 [ 0, %for.end ], [ %add, %while.body ]
  %cmp2 = icmp ne ptr %p.0, %add.ptr
  br i1 %cmp2, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %incdec.ptr = getelementptr inbounds nuw i32, ptr %p.0, i32 1
  %0 = load i32, ptr %p.0, align 4
  %add = add nsw i32 %sum.0, %0
  br label %while.cond, !llvm.loop !7

while.end:                                        ; preds = %while.cond
  %arraydecay3 = getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 0
  %sub.ptr.lhs.cast = ptrtoint ptr %add.ptr to i64
  %sub.ptr.rhs.cast = ptrtoint ptr %arraydecay3 to i64
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast
  %sub.ptr.div = sdiv exact i64 %sub.ptr.sub, 4
  %arrayidx4 = getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 7
  %add.ptr5 = getelementptr inbounds i32, ptr %arrayidx4, i64 -4
  %arraydecay6 = getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 0
  %add.ptr7 = getelementptr inbounds nuw i8, ptr %arraydecay6, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %st, ptr align 4 @__const.main.st, i64 16, i1 false)
  %y = getelementptr inbounds nuw %struct.anon, ptr %st, i32 0, i32 1
  %arrayidx8 = getelementptr inbounds [3 x i32], ptr %y, i64 0, i64 0
  %1 = load i32, ptr %add.ptr5, align 4
  %2 = load i32, ptr %add.ptr7, align 4
  %sub.ptr.lhs.cast9 = ptrtoint ptr %arrayidx4 to i64
  %sub.ptr.rhs.cast10 = ptrtoint ptr %add.ptr5 to i64
  %sub.ptr.sub11 = sub i64 %sub.ptr.lhs.cast9, %sub.ptr.rhs.cast10
  %sub.ptr.div12 = sdiv exact i64 %sub.ptr.sub11, 4
  %arrayidx13 = getelementptr inbounds i32, ptr %arrayidx8, i64 2
  %3 = load i32, ptr %arrayidx13, align 4
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %sum.0, i64 noundef %sub.ptr.div, i32 noundef %1, i32 noundef %2, i64 noundef %sub.ptr.div12, i32 noundef %3)
  %4 = load i32, ptr %add.ptr5, align 4
  %add14 = add nsw i32 %sum.0, %4
  %and = and i32 %add14, 127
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
!7 = distinct !{!7, !6}
