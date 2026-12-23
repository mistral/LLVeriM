; ModuleID = 'll/cpp_byvalue.O0raw.ll'
source_filename = "src/cpp_byvalue.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Pod = type { i64, i64, i64 }
%struct.Buf = type { i32, ptr }

$_ZN3BufC2ERKS_ = comdat any

$_ZN3BufD2Ev = comdat any

$_ZN3BufC2EOS_ = comdat any

$_ZNK3Buf3sumEv = comdat any

$_ZN3BufC2Ei = comdat any

@.str = private unnamed_addr constant [20 x i8] c"%d %d %d %d %d %ld\0A\00", align 1
@_ZL6copies = internal global i32 0, align 4

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local void @_Z6rotate3Pod(ptr dead_on_unwind noalias writable sret(%struct.Pod) align 8 %agg.result, ptr noundef byval(%struct.Pod) align 8 %p) #0 {
entry:
  %a = getelementptr inbounds nuw %struct.Pod, ptr %agg.result, i32 0, i32 0
  %b = getelementptr inbounds nuw %struct.Pod, ptr %p, i32 0, i32 1
  %0 = load i64, ptr %b, align 8
  store i64 %0, ptr %a, align 8
  %b1 = getelementptr inbounds nuw %struct.Pod, ptr %agg.result, i32 0, i32 1
  %c = getelementptr inbounds nuw %struct.Pod, ptr %p, i32 0, i32 2
  %1 = load i64, ptr %c, align 8
  store i64 %1, ptr %b1, align 8
  %c2 = getelementptr inbounds nuw %struct.Pod, ptr %agg.result, i32 0, i32 2
  %a3 = getelementptr inbounds nuw %struct.Pod, ptr %p, i32 0, i32 0
  %2 = load i64, ptr %a3, align 8
  store i64 %2, ptr %c2, align 8
  ret void
}

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #1 {
entry:
  %a = alloca %struct.Buf, align 8
  %c = alloca %struct.Buf, align 8
  %agg.tmp = alloca %struct.Buf, align 8
  %m = alloca %struct.Buf, align 8
  %p = alloca %struct.Pod, align 8
  %agg.tmp1 = alloca %struct.Pod, align 8
  call void @_ZL4makei(ptr dead_on_unwind writable sret(%struct.Buf) align 8 %a, i32 noundef 6)
  call void @_ZN3BufC2ERKS_(ptr noundef nonnull align 8 dereferenceable(16) %agg.tmp, ptr noundef nonnull align 8 dereferenceable(16) %a)
  call void @_ZL5twice3Buf(ptr dead_on_unwind writable sret(%struct.Buf) align 8 %c, ptr noundef align 8 %agg.tmp)
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %agg.tmp) #6
  call void @_ZN3BufC2EOS_(ptr noundef nonnull align 8 dereferenceable(16) %m, ptr noundef nonnull align 8 dereferenceable(16) %c) #6
  %a2 = getelementptr inbounds nuw %struct.Pod, ptr %agg.tmp1, i32 0, i32 0
  store i64 1, ptr %a2, align 8
  %b = getelementptr inbounds nuw %struct.Pod, ptr %agg.tmp1, i32 0, i32 1
  store i64 2, ptr %b, align 8
  %c3 = getelementptr inbounds nuw %struct.Pod, ptr %agg.tmp1, i32 0, i32 2
  store i64 3, ptr %c3, align 8
  call void @_Z6rotate3Pod(ptr dead_on_unwind writable sret(%struct.Pod) align 8 %p, ptr noundef byval(%struct.Pod) align 8 %agg.tmp1)
  %call = call noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %a)
  %call4 = call noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %m)
  %n = getelementptr inbounds nuw %struct.Buf, ptr %c, i32 0, i32 0
  %0 = load i32, ptr %n, align 8
  %n5 = getelementptr inbounds nuw %struct.Buf, ptr %m, i32 0, i32 0
  %1 = load i32, ptr %n5, align 8
  %2 = load i32, ptr @_ZL6copies, align 4
  %a6 = getelementptr inbounds nuw %struct.Pod, ptr %p, i32 0, i32 0
  %3 = load i64, ptr %a6, align 8
  %mul = mul nsw i64 %3, 100
  %b7 = getelementptr inbounds nuw %struct.Pod, ptr %p, i32 0, i32 1
  %4 = load i64, ptr %b7, align 8
  %mul8 = mul nsw i64 %4, 10
  %add = add nsw i64 %mul, %mul8
  %c9 = getelementptr inbounds nuw %struct.Pod, ptr %p, i32 0, i32 2
  %5 = load i64, ptr %c9, align 8
  %add10 = add nsw i64 %add, %5
  %call11 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %call4, i32 noundef %0, i32 noundef %1, i32 noundef %2, i64 noundef %add10)
  %call12 = call noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %a)
  %and = and i32 %call12, 127
  %6 = load i32, ptr @_ZL6copies, align 4
  %add13 = add nsw i32 %and, %6
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %m) #6
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %c) #6
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %a) #6
  ret i32 %add13
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal void @_ZL4makei(ptr dead_on_unwind noalias writable sret(%struct.Buf) align 8 %agg.result, i32 noundef %n) #0 {
entry:
  call void @_ZN3BufC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %agg.result, i32 noundef %n)
  %p = getelementptr inbounds nuw %struct.Buf, ptr %agg.result, i32 0, i32 1
  %0 = load ptr, ptr %p, align 8
  %arrayidx = getelementptr inbounds i32, ptr %0, i64 0
  store i32 100, ptr %arrayidx, align 4
  br i1 true, label %nrvo.skipdtor, label %nrvo.unused

nrvo.unused:                                      ; preds = %entry
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %agg.result) #6
  br label %nrvo.skipdtor

nrvo.skipdtor:                                    ; preds = %nrvo.unused, %entry
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal void @_ZL5twice3Buf(ptr dead_on_unwind noalias writable sret(%struct.Buf) align 8 %agg.result, ptr noundef align 8 %b) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %n = getelementptr inbounds nuw %struct.Buf, ptr %b, i32 0, i32 0
  %0 = load i32, ptr %n, align 8
  %cmp = icmp slt i32 %i.0, %0
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %p = getelementptr inbounds nuw %struct.Buf, ptr %b, i32 0, i32 1
  %1 = load ptr, ptr %p, align 8
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %1, i64 %idxprom
  %2 = load i32, ptr %arrayidx, align 4
  %mul = mul nsw i32 %2, 2
  store i32 %mul, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !5

for.end:                                          ; preds = %for.cond
  call void @_ZN3BufC2EOS_(ptr noundef nonnull align 8 dereferenceable(16) %agg.result, ptr noundef nonnull align 8 dereferenceable(16) %b) #6
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3BufC2ERKS_(ptr noundef nonnull align 8 dereferenceable(16) %this, ptr noundef nonnull align 8 dereferenceable(16) %o) unnamed_addr #0 comdat align 2 {
entry:
  %n = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  %n2 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 0
  %0 = load i32, ptr %n2, align 8
  store i32 %0, ptr %n, align 8
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %n3 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 0
  %1 = load i32, ptr %n3, align 8
  %conv = sext i32 %1 to i64
  %2 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %conv, i64 4)
  %3 = extractvalue { i64, i1 } %2, 1
  %4 = extractvalue { i64, i1 } %2, 0
  %5 = select i1 %3, i64 -1, i64 %4
  %call = call noalias noundef nonnull ptr @_Znam(i64 noundef %5) #7
  store ptr %call, ptr %p, align 8
  %6 = load i32, ptr @_ZL6copies, align 4
  %inc = add nsw i32 %6, 1
  store i32 %inc, ptr @_ZL6copies, align 4
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc9, %for.inc ]
  %n4 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  %7 = load i32, ptr %n4, align 8
  %cmp = icmp slt i32 %i.0, %7
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %p5 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 1
  %8 = load ptr, ptr %p5, align 8
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %8, i64 %idxprom
  %9 = load i32, ptr %arrayidx, align 4
  %p6 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %10 = load ptr, ptr %p6, align 8
  %idxprom7 = sext i32 %i.0 to i64
  %arrayidx8 = getelementptr inbounds i32, ptr %10, i64 %idxprom7
  store i32 %9, ptr %arrayidx8, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc9 = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) unnamed_addr #0 comdat align 2 {
entry:
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %0 = load ptr, ptr %p, align 8
  %isnull = icmp eq ptr %0, null
  br i1 %isnull, label %delete.end, label %delete.notnull

delete.notnull:                                   ; preds = %entry
  call void @_ZdaPv(ptr noundef %0) #8
  br label %delete.end

delete.end:                                       ; preds = %delete.notnull, %entry
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3BufC2EOS_(ptr noundef nonnull align 8 dereferenceable(16) %this, ptr noundef nonnull align 8 dereferenceable(16) %o) unnamed_addr #0 comdat align 2 {
entry:
  %n = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  %n2 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 0
  %0 = load i32, ptr %n2, align 8
  store i32 %0, ptr %n, align 8
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %p3 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 1
  %1 = load ptr, ptr %p3, align 8
  store ptr %1, ptr %p, align 8
  %p4 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 1
  store ptr null, ptr %p4, align 8
  %n5 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 0
  store i32 0, ptr %n5, align 8
  ret void
}

declare i32 @printf(ptr noundef, ...) #2

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %this) #0 comdat align 2 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %s.0 = phi i32 [ 0, %entry ], [ %add, %for.inc ]
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %n = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  %0 = load i32, ptr %n, align 8
  %cmp = icmp slt i32 %i.0, %0
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %1 = load ptr, ptr %p, align 8
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %1, i64 %idxprom
  %2 = load i32, ptr %arrayidx, align 4
  %add = add nsw i32 %s.0, %2
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !8

for.end:                                          ; preds = %for.cond
  ret i32 %s.0
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3BufC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %n) unnamed_addr #0 comdat align 2 {
entry:
  %n2 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  store i32 %n, ptr %n2, align 8
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %conv = sext i32 %n to i64
  %0 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %conv, i64 4)
  %1 = extractvalue { i64, i1 } %0, 1
  %2 = extractvalue { i64, i1 } %0, 0
  %3 = select i1 %1, i64 -1, i64 %2
  %call = call noalias noundef nonnull ptr @_Znam(i64 noundef %3) #7
  store ptr %call, ptr %p, align 8
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %cmp = icmp slt i32 %i.0, %n
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %mul = mul nsw i32 %i.0, %i.0
  %p3 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %4 = load ptr, ptr %p3, align 8
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %4, i64 %idxprom
  store i32 %mul, ptr %arrayidx, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !9

for.end:                                          ; preds = %for.cond
  ret void
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64) #3

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znam(i64 noundef) #4

; Function Attrs: nobuiltin nounwind
declare void @_ZdaPv(ptr noundef) #5

attributes #0 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress noinline norecurse nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nobuiltin allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nobuiltin nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind }
attributes #7 = { builtin allocsize(0) }
attributes #8 = { builtin nounwind }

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
