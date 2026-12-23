; ModuleID = 'src/cxx_templates.cpp'
source_filename = "src/cxx_templates.cpp"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Vec = type { [8 x i32], i32 }
%struct.Vec.2 = type { [4 x %struct.P], i32 }
%struct.P = type { i32, i32 }

@.str = private unnamed_addr constant [16 x i8] c"%d %d %d %d %d\0A\00", align 1

; Function Attrs: mustprogress nofree norecurse nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #0 {
entry:
  %v = alloca %struct.Vec, align 4
  %ps = alloca %struct.Vec.2, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %v) #4
  %size.i = getelementptr inbounds nuw i8, ptr %v, i64 32
  store i32 0, ptr %size.i, align 4, !tbaa !9
  br label %for.body

for.cond.cleanup:                                 ; preds = %_ZN3VecIiLi8EE4pushEi.exit
  %0 = load i32, ptr %size.i, align 4, !tbaa !9
  %cmp5.i = icmp sgt i32 %0, 0
  br i1 %cmp5.i, label %for.body.preheader.i, label %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_.exit"

for.body.preheader.i:                             ; preds = %for.cond.cleanup
  %wide.trip.count.i = zext nneg i32 %0 to i64
  br label %for.body.i

for.body.i:                                       ; preds = %for.body.i, %for.body.preheader.i
  %indvars.iv.i = phi i64 [ 0, %for.body.preheader.i ], [ %indvars.iv.next.i, %for.body.i ]
  %init.addr.06.i = phi i32 [ 0, %for.body.preheader.i ], [ %add.i.i, %for.body.i ]
  %arrayidx.i = getelementptr inbounds nuw [4 x i8], ptr %v, i64 %indvars.iv.i
  %1 = load i32, ptr %arrayidx.i, align 4, !tbaa !11
  %add.i.i = add nsw i32 %1, %init.addr.06.i
  %indvars.iv.next.i = add nuw nsw i64 %indvars.iv.i, 1
  %exitcond.not.i = icmp eq i64 %indvars.iv.next.i, %wide.trip.count.i
  br i1 %exitcond.not.i, label %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_.exit", label %for.body.i, !llvm.loop !12

"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_.exit":    ; preds = %for.body.i, %for.cond.cleanup
  %init.addr.0.lcssa.i = phi i32 [ 0, %for.cond.cleanup ], [ %add.i.i, %for.body.i ]
  br i1 %cmp5.i, label %for.body.preheader.i26, label %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_.exit"

for.body.preheader.i26:                           ; preds = %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_.exit"
  %wide.trip.count.i27 = zext nneg i32 %0 to i64
  br label %for.body.i28

for.body.i28:                                     ; preds = %for.body.i28, %for.body.preheader.i26
  %indvars.iv.i29 = phi i64 [ 0, %for.body.preheader.i26 ], [ %indvars.iv.next.i32, %for.body.i28 ]
  %init.addr.06.i30 = phi i32 [ 0, %for.body.preheader.i26 ], [ %cond.i.i.i, %for.body.i28 ]
  %arrayidx.i31 = getelementptr inbounds nuw [4 x i8], ptr %v, i64 %indvars.iv.i29
  %2 = load i32, ptr %arrayidx.i31, align 4, !tbaa !11
  %cond.i.i.i = tail call noundef i32 @llvm.smax.i32(i32 %init.addr.06.i30, i32 %2)
  %indvars.iv.next.i32 = add nuw nsw i64 %indvars.iv.i29, 1
  %exitcond.not.i33 = icmp eq i64 %indvars.iv.next.i32, %wide.trip.count.i27
  br i1 %exitcond.not.i33, label %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_.exit", label %for.body.i28, !llvm.loop !15

"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_.exit":    ; preds = %for.body.i28, %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_.exit"
  %init.addr.0.lcssa.i25 = phi i32 [ 0, %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_0EEiiT_.exit" ], [ %cond.i.i.i, %for.body.i28 ]
  call void @llvm.lifetime.start.p0(ptr nonnull %ps) #4
  %size.i34 = getelementptr inbounds nuw i8, ptr %ps, i64 32
  store i32 1, ptr %size.i34, align 8, !tbaa !16
  store i64 8589934593, ptr %ps, align 8
  store i32 2, ptr %size.i34, align 8, !tbaa !16
  %arrayidx.i42 = getelementptr inbounds nuw i8, ptr %ps, i64 8
  store i64 17179869187, ptr %arrayidx.i42, align 8
  store i32 3, ptr %size.i34, align 8, !tbaa !16
  %arrayidx.i49 = getelementptr inbounds nuw i8, ptr %ps, i64 16
  store i64 25769803781, ptr %arrayidx.i49, align 8
  br label %for.body.i55

for.body.i55:                                     ; preds = %for.body.i55, %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_.exit"
  %indvars.iv.i56 = phi i64 [ 0, %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_.exit" ], [ %indvars.iv.next.i58, %for.body.i55 ]
  %init.sroa.0.07.i = phi i64 [ 0, %"_ZNK3VecIiLi8EE4foldIZ4mainE3$_1EEiiT_.exit" ], [ %retval.sroa.0.0.insert.insert.i.i.i, %for.body.i55 ]
  %arrayidx.i57 = getelementptr inbounds nuw [8 x i8], ptr %ps, i64 %indvars.iv.i56
  %agg.tmp2.sroa.0.0.copyload.i = load i64, ptr %arrayidx.i57, align 8
  %a.sroa.2.0.extract.shift.i.i = and i64 %init.sroa.0.07.i, -4294967296
  %add.i.i.i = add i64 %agg.tmp2.sroa.0.0.copyload.i, %init.sroa.0.07.i
  %add6.i.i.i = add i64 %agg.tmp2.sroa.0.0.copyload.i, %a.sroa.2.0.extract.shift.i.i
  %retval.sroa.2.0.insert.ext.i.i.i = and i64 %add6.i.i.i, -4294967296
  %retval.sroa.0.0.insert.ext.i.i.i = and i64 %add.i.i.i, 4294967295
  %retval.sroa.0.0.insert.insert.i.i.i = or disjoint i64 %retval.sroa.2.0.insert.ext.i.i.i, %retval.sroa.0.0.insert.ext.i.i.i
  %indvars.iv.next.i58 = add nuw nsw i64 %indvars.iv.i56, 1
  %exitcond.not.i59 = icmp eq i64 %indvars.iv.next.i58, 3
  br i1 %exitcond.not.i59, label %"_ZNK3VecI1PLi4EE4foldIZ4mainE3$_2EES0_S0_T_.exit", label %for.body.i55, !llvm.loop !18

"_ZNK3VecI1PLi4EE4foldIZ4mainE3$_2EES0_S0_T_.exit": ; preds = %for.body.i55
  %t.sroa.0.0.extract.trunc = trunc i64 %add.i.i.i to i32
  %t.sroa.4.0.extract.shift = lshr i64 %add6.i.i.i, 32
  %t.sroa.4.0.extract.trunc = trunc nuw i64 %t.sroa.4.0.extract.shift to i32
  %call18 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %init.addr.0.lcssa.i, i32 noundef %init.addr.0.lcssa.i25, i32 noundef %t.sroa.0.0.extract.trunc, i32 noundef %t.sroa.4.0.extract.trunc, i32 noundef 15)
  call void @llvm.lifetime.end.p0(ptr nonnull %ps) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %v) #4
  ret i32 %init.addr.0.lcssa.i

for.body:                                         ; preds = %entry, %_ZN3VecIiLi8EE4pushEi.exit
  %i.066 = phi i32 [ 1, %entry ], [ %inc, %_ZN3VecIiLi8EE4pushEi.exit ]
  %3 = load i32, ptr %size.i, align 4, !tbaa !9
  %cmp.i61 = icmp slt i32 %3, 8
  br i1 %cmp.i61, label %if.then.i62, label %_ZN3VecIiLi8EE4pushEi.exit

if.then.i62:                                      ; preds = %for.body
  %mul = mul nuw nsw i32 %i.066, 7
  %rem = urem i32 %mul, 11
  %inc.i63 = add nsw i32 %3, 1
  store i32 %inc.i63, ptr %size.i, align 4, !tbaa !9
  %idxprom.i64 = sext i32 %3 to i64
  %arrayidx.i65 = getelementptr inbounds [4 x i8], ptr %v, i64 %idxprom.i64
  store i32 %rem, ptr %arrayidx.i65, align 4, !tbaa !11
  br label %_ZN3VecIiLi8EE4pushEi.exit

_ZN3VecIiLi8EE4pushEi.exit:                       ; preds = %for.body, %if.then.i62
  %inc = add nuw nsw i32 %i.066, 1
  %exitcond.not = icmp eq i32 %inc, 11
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !19
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #3

attributes #0 = { mustprogress nofree norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C++ TBAA"}
!9 = !{!10, !6, i64 32}
!10 = !{!"_ZTS3VecIiLi8EE", !7, i64 0, !6, i64 32}
!11 = !{!6, !6, i64 0}
!12 = distinct !{!12, !13, !14}
!13 = !{!"llvm.loop.mustprogress"}
!14 = !{!"llvm.loop.unroll.disable"}
!15 = distinct !{!15, !13, !14}
!16 = !{!17, !6, i64 32}
!17 = !{!"_ZTS3VecI1PLi4EE", !7, i64 0, !6, i64 32}
!18 = distinct !{!18, !13, !14}
!19 = distinct !{!19, !13, !14}
