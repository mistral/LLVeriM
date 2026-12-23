; ModuleID = 'll/struct_abi.O0raw.ll'
source_filename = "src/struct_abi.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Mixed = type { double, i32 }
%struct.Big = type { [5 x i64] }
%struct.Small = type { i32, i32 }

@.str = private unnamed_addr constant [20 x i8] c"%d %d %d %lld %lld\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %m = alloca %struct.Mixed, align 8
  %b = alloca %struct.Big, align 8
  %call = call i64 @mk_small(i32 noundef 7)
  %call1 = call { double, i32 } @mk_mixed(i32 noundef 9)
  %0 = getelementptr inbounds nuw { double, i32 }, ptr %m, i32 0, i32 0
  %1 = extractvalue { double, i32 } %call1, 0
  store double %1, ptr %0, align 8
  %2 = getelementptr inbounds nuw { double, i32 }, ptr %m, i32 0, i32 1
  %3 = extractvalue { double, i32 } %call1, 1
  store i32 %3, ptr %2, align 8
  call void @mk_big(ptr dead_on_unwind writable sret(%struct.Big) align 8 %b, i32 noundef 3)
  %v = getelementptr inbounds nuw %struct.Big, ptr %b, i32 0, i32 0
  %arrayidx = getelementptr inbounds [5 x i64], ptr %v, i64 0, i64 4
  store i64 1, ptr %arrayidx, align 8
  %call2 = call i32 @sum_small(i64 %call)
  %d = getelementptr inbounds nuw %struct.Mixed, ptr %m, i32 0, i32 0
  %4 = load double, ptr %d, align 8
  %conv = fptosi double %4 to i32
  %i = getelementptr inbounds nuw %struct.Mixed, ptr %m, i32 0, i32 1
  %5 = load i32, ptr %i, align 8
  %v3 = getelementptr inbounds nuw %struct.Big, ptr %b, i32 0, i32 0
  %arrayidx4 = getelementptr inbounds [5 x i64], ptr %v3, i64 0, i64 1
  %6 = load i64, ptr %arrayidx4, align 8
  %call5 = call i64 @sum_big(ptr noundef byval(%struct.Big) align 8 %b)
  %call6 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call2, i32 noundef %conv, i32 noundef %5, i64 noundef %6, i64 noundef %call5)
  %call7 = call i64 @sum_big(ptr noundef byval(%struct.Big) align 8 %b)
  %and = and i64 %call7, 127
  %conv8 = trunc i64 %and to i32
  ret i32 %conv8
}

; Function Attrs: noinline nounwind uwtable
define internal i64 @mk_small(i32 noundef %x) #0 {
entry:
  %retval = alloca %struct.Small, align 4
  %a = getelementptr inbounds nuw %struct.Small, ptr %retval, i32 0, i32 0
  store i32 %x, ptr %a, align 4
  %b = getelementptr inbounds nuw %struct.Small, ptr %retval, i32 0, i32 1
  %sub = sub nsw i32 0, %x
  store i32 %sub, ptr %b, align 4
  %0 = load i64, ptr %retval, align 4
  ret i64 %0
}

; Function Attrs: noinline nounwind uwtable
define internal { double, i32 } @mk_mixed(i32 noundef %x) #0 {
entry:
  %retval = alloca %struct.Mixed, align 8
  %d = getelementptr inbounds nuw %struct.Mixed, ptr %retval, i32 0, i32 0
  %conv = sitofp i32 %x to double
  %mul = fmul double %conv, 5.000000e-01
  store double %mul, ptr %d, align 8
  %i = getelementptr inbounds nuw %struct.Mixed, ptr %retval, i32 0, i32 1
  %mul1 = mul nsw i32 %x, 3
  store i32 %mul1, ptr %i, align 8
  %0 = getelementptr i8, ptr %retval, i64 12
  call void @llvm.memset.p0.i64(ptr align 4 %0, i8 0, i64 4, i1 false)
  %1 = load { double, i32 }, ptr %retval, align 8
  ret { double, i32 } %1
}

; Function Attrs: noinline nounwind uwtable
define internal void @mk_big(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %agg.result, i32 noundef %x) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, 5
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %conv = sext i32 %x to i64
  %mul = mul nsw i32 8, %i.0
  %sh_prom = zext i32 %mul to i64
  %shl = shl i64 %conv, %sh_prom
  %v = getelementptr inbounds nuw %struct.Big, ptr %agg.result, i32 0, i32 0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [5 x i64], ptr %v, i64 0, i64 %idxprom
  store i64 %shl, ptr %arrayidx, align 8
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  ret void
}

declare i32 @printf(ptr noundef, ...) #1

; Function Attrs: noinline nounwind uwtable
define internal i32 @sum_small(i64 %s.coerce) #0 {
entry:
  %s = alloca %struct.Small, align 4
  store i64 %s.coerce, ptr %s, align 4
  %a = getelementptr inbounds nuw %struct.Small, ptr %s, i32 0, i32 0
  %0 = load i32, ptr %a, align 4
  %mul = mul nsw i32 %0, 10
  %b = getelementptr inbounds nuw %struct.Small, ptr %s, i32 0, i32 1
  %1 = load i32, ptr %b, align 4
  %add = add nsw i32 %mul, %1
  ret i32 %add
}

; Function Attrs: noinline nounwind uwtable
define internal i64 @sum_big(ptr noundef byval(%struct.Big) align 8 %b) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %s.0 = phi i64 [ 0, %entry ], [ %add, %for.inc ]
  %cmp = icmp slt i32 %i.0, 5
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %v = getelementptr inbounds nuw %struct.Big, ptr %b, i32 0, i32 0
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds [5 x i64], ptr %v, i64 0, i64 %idxprom
  %0 = load i64, ptr %arrayidx, align 8
  %add = add nsw i64 %s.0, %0
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret i64 %s.0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }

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
