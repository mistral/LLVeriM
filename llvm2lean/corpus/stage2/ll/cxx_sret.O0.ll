; ModuleID = 'll/cxx_sret.O0raw.ll'
source_filename = "src/cxx_sret.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Buf = type { i32, ptr }

$_ZN3BufC2ERKS_ = comdat any

$_ZN3BufD2Ev = comdat any

$_ZN3BufC2EOS_ = comdat any

$_ZNK3Buf3sumEv = comdat any

$_ZN3BufC2Ei = comdat any

@.str = private unnamed_addr constant [13 x i8] c"%d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress noinline norecurse uwtable
define dso_local noundef i32 @main() #0 personality ptr @__gxx_personality_v0 {
entry:
  %a = alloca %struct.Buf, align 8
  %c = alloca %struct.Buf, align 8
  %agg.tmp = alloca %struct.Buf, align 8
  %m = alloca %struct.Buf, align 8
  call void @_ZL4makei(ptr dead_on_unwind writable sret(%struct.Buf) align 8 %a, i32 noundef 6)
  invoke void @_ZN3BufC2ERKS_(ptr noundef nonnull align 8 dereferenceable(16) %agg.tmp, ptr noundef nonnull align 8 dereferenceable(16) %a)
          to label %invoke.cont unwind label %lpad

invoke.cont:                                      ; preds = %entry
  invoke void @_ZL5twice3Buf(ptr dead_on_unwind writable sret(%struct.Buf) align 8 %c, ptr noundef align 8 %agg.tmp)
          to label %invoke.cont2 unwind label %lpad1

invoke.cont2:                                     ; preds = %invoke.cont
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %agg.tmp) #7
  call void @_ZN3BufC2EOS_(ptr noundef nonnull align 8 dereferenceable(16) %m, ptr noundef nonnull align 8 dereferenceable(16) %c) #7
  %call = invoke noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %a)
          to label %invoke.cont4 unwind label %lpad3

invoke.cont4:                                     ; preds = %invoke.cont2
  %call6 = invoke noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %m)
          to label %invoke.cont5 unwind label %lpad3

invoke.cont5:                                     ; preds = %invoke.cont4
  %n = getelementptr inbounds nuw %struct.Buf, ptr %c, i32 0, i32 0
  %0 = load i32, ptr %n, align 8
  %n7 = getelementptr inbounds nuw %struct.Buf, ptr %m, i32 0, i32 0
  %1 = load i32, ptr %n7, align 8
  %call9 = invoke i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %call6, i32 noundef %0, i32 noundef %1)
          to label %invoke.cont8 unwind label %lpad3

invoke.cont8:                                     ; preds = %invoke.cont5
  %call11 = invoke noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %a)
          to label %invoke.cont10 unwind label %lpad3

invoke.cont10:                                    ; preds = %invoke.cont8
  %and = and i32 %call11, 127
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %m) #7
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %c) #7
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %a) #7
  ret i32 %and

lpad:                                             ; preds = %entry
  %2 = landingpad { ptr, i32 }
          cleanup
  %3 = extractvalue { ptr, i32 } %2, 0
  %4 = extractvalue { ptr, i32 } %2, 1
  br label %ehcleanup

lpad1:                                            ; preds = %invoke.cont
  %5 = landingpad { ptr, i32 }
          cleanup
  %6 = extractvalue { ptr, i32 } %5, 0
  %7 = extractvalue { ptr, i32 } %5, 1
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %agg.tmp) #7
  br label %ehcleanup

lpad3:                                            ; preds = %invoke.cont8, %invoke.cont5, %invoke.cont4, %invoke.cont2
  %8 = landingpad { ptr, i32 }
          cleanup
  %9 = extractvalue { ptr, i32 } %8, 0
  %10 = extractvalue { ptr, i32 } %8, 1
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %m) #7
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %c) #7
  br label %ehcleanup

ehcleanup:                                        ; preds = %lpad3, %lpad1, %lpad
  %ehselector.slot.0 = phi i32 [ %10, %lpad3 ], [ %7, %lpad1 ], [ %4, %lpad ]
  %exn.slot.0 = phi ptr [ %9, %lpad3 ], [ %6, %lpad1 ], [ %3, %lpad ]
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %a) #7
  br label %eh.resume

eh.resume:                                        ; preds = %ehcleanup
  %lpad.val = insertvalue { ptr, i32 } poison, ptr %exn.slot.0, 0
  %lpad.val12 = insertvalue { ptr, i32 } %lpad.val, i32 %ehselector.slot.0, 1
  resume { ptr, i32 } %lpad.val12
}

; Function Attrs: mustprogress noinline uwtable
define internal void @_ZL4makei(ptr dead_on_unwind noalias writable sret(%struct.Buf) align 8 %agg.result, i32 noundef %n) #1 {
entry:
  call void @_ZN3BufC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %agg.result, i32 noundef %n)
  %p = getelementptr inbounds nuw %struct.Buf, ptr %agg.result, i32 0, i32 1
  %0 = load ptr, ptr %p, align 8
  %arrayidx = getelementptr inbounds i32, ptr %0, i64 0
  store i32 100, ptr %arrayidx, align 4
  br i1 true, label %nrvo.skipdtor, label %nrvo.unused

nrvo.unused:                                      ; preds = %entry
  call void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %agg.result) #7
  br label %nrvo.skipdtor

nrvo.skipdtor:                                    ; preds = %nrvo.unused, %entry
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define internal void @_ZL5twice3Buf(ptr dead_on_unwind noalias writable sret(%struct.Buf) align 8 %agg.result, ptr noundef align 8 %b) #2 {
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
  call void @_ZN3BufC2EOS_(ptr noundef nonnull align 8 dereferenceable(16) %agg.result, ptr noundef nonnull align 8 dereferenceable(16) %b) #7
  ret void
}

; Function Attrs: mustprogress noinline uwtable
define linkonce_odr dso_local void @_ZN3BufC2ERKS_(ptr noundef nonnull align 8 dereferenceable(16) %this, ptr noundef nonnull align 8 dereferenceable(16) %o) unnamed_addr #1 comdat align 2 {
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
  %call = call noalias noundef nonnull ptr @_Znam(i64 noundef %5) #8
  store ptr %call, ptr %p, align 8
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc, %for.inc ]
  %n4 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  %6 = load i32, ptr %n4, align 8
  %cmp = icmp slt i32 %i.0, %6
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  %p5 = getelementptr inbounds nuw %struct.Buf, ptr %o, i32 0, i32 1
  %7 = load ptr, ptr %p5, align 8
  %idxprom = sext i32 %i.0 to i64
  %arrayidx = getelementptr inbounds i32, ptr %7, i64 %idxprom
  %8 = load i32, ptr %arrayidx, align 4
  %p6 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %9 = load ptr, ptr %p6, align 8
  %idxprom7 = sext i32 %i.0 to i64
  %arrayidx8 = getelementptr inbounds i32, ptr %9, i64 %idxprom7
  store i32 %8, ptr %arrayidx8, align 4
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc = add nsw i32 %i.0, 1
  br label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  ret void
}

declare i32 @__gxx_personality_v0(...)

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3BufD2Ev(ptr noundef nonnull align 8 dead_on_return(16) dereferenceable(16) %this) unnamed_addr #2 comdat align 2 {
entry:
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %0 = load ptr, ptr %p, align 8
  %isnull = icmp eq ptr %0, null
  br i1 %isnull, label %delete.end, label %delete.notnull

delete.notnull:                                   ; preds = %entry
  call void @_ZdaPv(ptr noundef %0) #9
  br label %delete.end

delete.end:                                       ; preds = %delete.notnull, %entry
  ret void
}

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local void @_ZN3BufC2EOS_(ptr noundef nonnull align 8 dereferenceable(16) %this, ptr noundef nonnull align 8 dereferenceable(16) %o) unnamed_addr #2 comdat align 2 {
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

declare i32 @printf(ptr noundef, ...) #3

; Function Attrs: mustprogress noinline nounwind uwtable
define linkonce_odr dso_local noundef i32 @_ZNK3Buf3sumEv(ptr noundef nonnull align 8 dereferenceable(16) %this) #2 comdat align 2 {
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

; Function Attrs: mustprogress noinline uwtable
define linkonce_odr dso_local void @_ZN3BufC2Ei(ptr noundef nonnull align 8 dereferenceable(16) %this, i32 noundef %n) unnamed_addr #1 comdat align 2 {
entry:
  %n2 = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 0
  store i32 %n, ptr %n2, align 8
  %p = getelementptr inbounds nuw %struct.Buf, ptr %this, i32 0, i32 1
  %conv = sext i32 %n to i64
  %0 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %conv, i64 4)
  %1 = extractvalue { i64, i1 } %0, 1
  %2 = extractvalue { i64, i1 } %0, 0
  %3 = select i1 %1, i64 -1, i64 %2
  %call = call noalias noundef nonnull ptr @_Znam(i64 noundef %3) #8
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
declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64) #4

; Function Attrs: nobuiltin allocsize(0)
declare noundef nonnull ptr @_Znam(i64 noundef) #5

; Function Attrs: nobuiltin nounwind
declare void @_ZdaPv(ptr noundef) #6

attributes #0 = { mustprogress noinline norecurse uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress noinline uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #5 = { nobuiltin allocsize(0) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nobuiltin nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nounwind }
attributes #8 = { builtin allocsize(0) }
attributes #9 = { builtin nounwind }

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
