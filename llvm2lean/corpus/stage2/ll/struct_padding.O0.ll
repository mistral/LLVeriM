; ModuleID = 'll/struct_padding.O0raw.ll'
source_filename = "src/struct_padding.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.P = type <{ i8, i64 }>
%struct.S = type { i8, i32, i8, double, i16 }

@__const.main.s = private unnamed_addr constant { i8, [3 x i8], i32, i8, [7 x i8], double, i16, [6 x i8] } { i8 97, [3 x i8] zeroinitializer, i32 42, i8 98, [7 x i8] zeroinitializer, double 1.500000e+00, i16 -3, [6 x i8] zeroinitializer }, align 8
@__const.main.p = private unnamed_addr constant %struct.P <{ i8 1, i64 72623859790382856 }>, align 1
@.str = private unnamed_addr constant [16 x i8] c"%u %u %u %u %u\0A\00", align 1
@.str.1 = private unnamed_addr constant [12 x i8] c"%d %d %lld\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %s = alloca %struct.S, align 8
  %t = alloca %struct.S, align 8
  %p = alloca %struct.P, align 1
  %arr = alloca [3 x %struct.S], align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %s, ptr align 8 @__const.main.s, i64 32, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %t, ptr align 8 %s, i64 32, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %p, ptr align 1 @__const.main.p, i64 9, i1 false)
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef 32, i32 noundef 4, i32 noundef 16, i32 noundef 24, i32 noundef 9)
  %i = getelementptr inbounds nuw %struct.S, ptr %t, i32 0, i32 1
  %0 = load i32, ptr %i, align 4
  %c = getelementptr inbounds nuw %struct.S, ptr %t, i32 0, i32 0
  %1 = load i8, ptr %c, align 8
  %conv = sext i8 %1 to i32
  %add = add nsw i32 %0, %conv
  %d = getelementptr inbounds nuw %struct.S, ptr %t, i32 0, i32 2
  %2 = load i8, ptr %d, align 8
  %conv1 = sext i8 %2 to i32
  %add2 = add nsw i32 %add, %conv1
  %s3 = getelementptr inbounds nuw %struct.S, ptr %t, i32 0, i32 4
  %3 = load i16, ptr %s3, align 8
  %conv4 = sext i16 %3 to i32
  %b = getelementptr inbounds nuw %struct.P, ptr %p, i32 0, i32 1
  %4 = load i64, ptr %b, align 1
  %call5 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %add2, i32 noundef %conv4, i64 noundef %4)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %arr, ptr align 8 %s, i64 32, i1 false)
  %arrayinit.element = getelementptr inbounds %struct.S, ptr %arr, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %arrayinit.element, ptr align 8 %t, i64 32, i1 false)
  %arrayinit.element6 = getelementptr inbounds %struct.S, ptr %arr, i64 2
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %arrayinit.element6, ptr align 8 %s, i64 32, i1 false)
  %arrayidx = getelementptr inbounds [3 x %struct.S], ptr %arr, i64 0, i64 1
  %i7 = getelementptr inbounds nuw %struct.S, ptr %arrayidx, i32 0, i32 1
  store i32 7, ptr %i7, align 4
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %sum.0 = phi i32 [ 0, %entry ], [ %add15, %for.inc ]
  %k.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %k.0, 3
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %idxprom = sext i32 %k.0 to i64
  %arrayidx9 = getelementptr inbounds [3 x %struct.S], ptr %arr, i64 0, i64 %idxprom
  %i10 = getelementptr inbounds nuw %struct.S, ptr %arrayidx9, i32 0, i32 1
  %5 = load i32, ptr %i10, align 4
  %idxprom11 = sext i32 %k.0 to i64
  %arrayidx12 = getelementptr inbounds [3 x %struct.S], ptr %arr, i64 0, i64 %idxprom11
  %x = getelementptr inbounds nuw %struct.S, ptr %arrayidx12, i32 0, i32 3
  %6 = load double, ptr %x, align 16
  %conv13 = fptosi double %6 to i32
  %add14 = add nsw i32 %5, %conv13
  %add15 = add nsw i32 %sum.0, %add14
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %k.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %and = and i32 %sum.0, 127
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
