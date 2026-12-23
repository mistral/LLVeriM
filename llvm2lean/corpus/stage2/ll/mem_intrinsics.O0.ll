; ModuleID = 'll/mem_intrinsics.O0raw.ll'
source_filename = "src/mem_intrinsics.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%u %d %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca [64 x i8], align 16
  %b = alloca [64 x i8], align 16
  %arraydecay = getelementptr inbounds [64 x i8], ptr %a, i64 0, i64 0
  call void @llvm.memset.p0.i64(ptr align 16 %arraydecay, i8 -85, i64 64, i1 false)
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 64
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %conv = trunc i32 %i.0 to i8
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [64 x i8], ptr %b, i64 0, i64 %idxprom
  store i8 %conv, ptr %arrayidx, align 1
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  %arraydecay1 = getelementptr inbounds [64 x i8], ptr %a, i64 0, i64 0
  %add.ptr = getelementptr inbounds i8, ptr %arraydecay1, i64 8
  %arraydecay2 = getelementptr inbounds [64 x i8], ptr %b, i64 0, i64 0
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %add.ptr, ptr align 16 %arraydecay2, i64 16, i1 false)
  %arraydecay3 = getelementptr inbounds [64 x i8], ptr %b, i64 0, i64 0
  %add.ptr4 = getelementptr inbounds i8, ptr %arraydecay3, i64 4
  %arraydecay5 = getelementptr inbounds [64 x i8], ptr %b, i64 0, i64 0
  call void @llvm.memmove.p0.p0.i64(ptr align 4 %add.ptr4, ptr align 16 %arraydecay5, i64 32, i1 false)
  br label %for.cond7

for.cond7:                                        ; preds = %for.inc18, %for.end
  %s.0 = phi i32 [ 0, %for.end ], [ %add17, %for.inc18 ]
  %i6.0 = phi i32 [ 0, %for.end ], [ %inc19, %for.inc18 ]
  %cmp8 = icmp slt i32 %i6.0, 64
  br i1 %cmp8, label %for.body10, label %for.end20

for.body10:                                       ; preds = %for.cond7
  %mul = mul i32 %s.0, 7
  %idxprom11 = sext i32 %i6.0 to i64
  %arrayidx12 = getelementptr inbounds [64 x i8], ptr %a, i64 0, i64 %idxprom11
  %0 = load i8, ptr %arrayidx12, align 1
  %conv13 = zext i8 %0 to i32
  %add = add i32 %mul, %conv13
  %idxprom14 = sext i32 %i6.0 to i64
  %arrayidx15 = getelementptr inbounds [64 x i8], ptr %b, i64 0, i64 %idxprom14
  %1 = load i8, ptr %arrayidx15, align 1
  %conv16 = zext i8 %1 to i32
  %add17 = add i32 %add, %conv16
  br label %for.inc18

for.inc18:                                        ; preds = %for.body10
  %inc19 = add nsw i32 %i6.0, 1
  br label %for.cond7, !llvm.loop !7

for.end20:                                        ; preds = %for.cond7
  %arrayidx21 = getelementptr inbounds [64 x i8], ptr %a, i64 0, i64 23
  %2 = load i8, ptr %arrayidx21, align 1
  %conv22 = zext i8 %2 to i32
  %arrayidx23 = getelementptr inbounds [64 x i8], ptr %b, i64 0, i64 35
  %3 = load i8, ptr %arrayidx23, align 1
  %conv24 = zext i8 %3 to i32
  %call = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %s.0, i32 noundef %conv22, i32 noundef %conv24)
  %and = and i32 %s.0, 127
  ret i32 %and
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memmove.p0.p0.i64(ptr writeonly captures(none), ptr readonly captures(none), i64, i1 immarg) #2

declare i32 @printf(ptr noundef, ...) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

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
