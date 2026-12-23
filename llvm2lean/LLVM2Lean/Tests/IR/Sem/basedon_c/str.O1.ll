; ModuleID = 'str.c'
source_filename = "str.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.node = type { i32, ptr }

@__const.main.n3 = private unnamed_addr constant { i32, [4 x i8], ptr } { i32 3, [4 x i8] zeroinitializer, ptr null }, align 8
@__const.main.a = private unnamed_addr constant [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 16
@.str = private unnamed_addr constant [4 x i8] c"abc\00", align 1
@.str.1 = private unnamed_addr constant [5 x i8] c"defa\00", align 1
@.str.2 = private unnamed_addr constant [22 x i8] c"%d %d %d %d %d %s %d\0A\00", align 1
@.str.3 = private unnamed_addr constant [7 x i8] c"banana\00", align 1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @count(ptr nofree noundef readonly captures(none) %s, i32 noundef %c) local_unnamed_addr #0 {
entry:
  %0 = load i8, ptr %s, align 1, !tbaa !9
  %tobool.not5 = icmp eq i8 %0, 0
  br i1 %tobool.not5, label %for.end, label %for.body

for.body:                                         ; preds = %entry, %for.body
  %1 = phi i8 [ %2, %for.body ], [ %0, %entry ]
  %n.07 = phi i32 [ %add, %for.body ], [ 0, %entry ]
  %s.addr.06 = phi ptr [ %incdec.ptr, %for.body ], [ %s, %entry ]
  %conv = sext i8 %1 to i32
  %cmp = icmp eq i32 %c, %conv
  %conv1 = zext i1 %cmp to i32
  %add = add nuw nsw i32 %n.07, %conv1
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %s.addr.06, i64 1
  %2 = load i8, ptr %incdec.ptr, align 1, !tbaa !9
  %tobool.not = icmp eq i8 %2, 0
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !10

for.end:                                          ; preds = %for.body, %entry
  %n.0.lcssa = phi i32 [ 0, %entry ], [ %add, %for.body ]
  ret i32 %n.0.lcssa
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable
define dso_local i32 @listsum(ptr nofree noundef readonly captures(address_is_null) %l) local_unnamed_addr #2 {
entry:
  %tobool.not4 = icmp eq ptr %l, null
  br i1 %tobool.not4, label %for.end, label %for.body

for.body:                                         ; preds = %entry, %for.body
  %s.06 = phi i32 [ %add, %for.body ], [ 0, %entry ]
  %l.addr.05 = phi ptr [ %1, %for.body ], [ %l, %entry ]
  %0 = load i32, ptr %l.addr.05, align 8, !tbaa !13
  %add = add nsw i32 %0, %s.06
  %next = getelementptr inbounds nuw i8, ptr %l.addr.05, i64 8
  %1 = load ptr, ptr %next, align 8, !tbaa !17
  %tobool.not = icmp eq ptr %1, null
  br i1 %tobool.not, label %for.end, label %for.body, !llvm.loop !18

for.end:                                          ; preds = %for.body, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add, %for.body ]
  ret i32 %s.0.lcssa
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @copy(ptr noalias nofree noundef writeonly captures(none) %d, ptr noalias nofree noundef readonly captures(none) %s, i32 noundef %n) local_unnamed_addr #3 {
entry:
  %cmp6 = icmp sgt i32 %n, 0
  br i1 %cmp6, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  ret void

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %s, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !19
  %add = add nsw i32 %0, 1
  %arrayidx2 = getelementptr inbounds nuw [4 x i8], ptr %d, i64 %indvars.iv
  store i32 %add, ptr %arrayidx2, align 4, !tbaa !19
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !20
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable
define dso_local void @clear(ptr nofree noundef writeonly captures(none) initializes((0, 16)) %buf) local_unnamed_addr #4 {
entry:
  tail call void @llvm.memset.p0.i64(ptr noundef nonnull align 1 dereferenceable(16) %buf, i8 0, i64 16, i1 false)
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #5

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @cat2(ptr nofree noundef writeonly captures(none) %d, ptr nofree noundef readonly captures(none) %a, ptr nofree noundef readonly captures(none) %b) local_unnamed_addr #6 {
entry:
  %call = tail call i64 @strlen(ptr noundef nonnull dereferenceable(1) %a) #11
  %call1 = tail call i64 @strlen(ptr noundef nonnull dereferenceable(1) %b) #11
  tail call void @llvm.memcpy.p0.p0.i64(ptr align 1 %d, ptr nonnull align 1 %a, i64 %call, i1 false)
  %add.ptr = getelementptr inbounds nuw i8, ptr %d, i64 %call
  %add = add i64 %call1, 1
  tail call void @llvm.memcpy.p0.p0.i64(ptr align 1 %add.ptr, ptr nonnull align 1 %b, i64 %add, i1 false)
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read)
declare i64 @strlen(ptr noundef captures(none)) local_unnamed_addr #7

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #8 {
entry:
  %n3 = alloca %struct.node, align 8
  %n2 = alloca %struct.node, align 8
  %n1 = alloca %struct.node, align 8
  %b = alloca [4 x i32], align 16
  %buf = alloca [16 x i8], align 16
  %out = alloca [32 x i8], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %n3) #11
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(16) %n3, ptr noundef nonnull align 8 dereferenceable(16) @__const.main.n3, i64 16, i1 false)
  call void @llvm.lifetime.start.p0(ptr nonnull %n2) #11
  store i32 2, ptr %n2, align 8, !tbaa !13
  %0 = getelementptr inbounds nuw i8, ptr %n2, i64 4
  store i32 0, ptr %0, align 4
  %next = getelementptr inbounds nuw i8, ptr %n2, i64 8
  store ptr %n3, ptr %next, align 8, !tbaa !17
  call void @llvm.lifetime.start.p0(ptr nonnull %n1) #11
  store i32 1, ptr %n1, align 8, !tbaa !13
  %1 = getelementptr inbounds nuw i8, ptr %n1, i64 4
  store i32 0, ptr %1, align 4
  %next2 = getelementptr inbounds nuw i8, ptr %n1, i64 8
  store ptr %n2, ptr %next2, align 8, !tbaa !17
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #11
  call void @llvm.lifetime.start.p0(ptr nonnull %buf) #11
  call void @llvm.lifetime.start.p0(ptr nonnull %out) #11
  call void @copy(ptr noundef nonnull %b, ptr noundef nonnull @__const.main.a, i32 noundef 4)
  call void @clear(ptr noundef nonnull %buf)
  call void @cat2(ptr noundef nonnull %out, ptr noundef nonnull @.str, ptr noundef nonnull @.str.1)
  %call = call i32 @count(ptr noundef nonnull @.str.3, i32 noundef 97)
  %call6 = call i32 @listsum(ptr noundef nonnull %n1)
  %arrayidx = getelementptr inbounds nuw i8, ptr %b, i64 12
  %2 = load i32, ptr %arrayidx, align 4, !tbaa !19
  %arrayidx7 = getelementptr inbounds nuw i8, ptr %buf, i64 5
  %3 = load i8, ptr %arrayidx7, align 1, !tbaa !9
  %conv = sext i8 %3 to i32
  %call8 = tail call fastcc i32 @apply()
  %call11 = call i64 @strlen(ptr noundef nonnull dereferenceable(1) %out) #11
  %conv12 = trunc i64 %call11 to i32
  %call13 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %call, i32 noundef %call6, i32 noundef %2, i32 noundef %conv, i32 noundef %call8, ptr noundef nonnull %out, i32 noundef %conv12)
  call void @llvm.lifetime.end.p0(ptr nonnull %out) #11
  call void @llvm.lifetime.end.p0(ptr nonnull %buf) #11
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #11
  call void @llvm.lifetime.end.p0(ptr nonnull %n1) #11
  call void @llvm.lifetime.end.p0(ptr nonnull %n2) #11
  call void @llvm.lifetime.end.p0(ptr nonnull %n3) #11
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #9

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define internal fastcc noundef i32 @apply() unnamed_addr #10 {
entry:
  ret i32 25
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree noinline norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #6 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: read) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #9 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #11 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"Homebrew clang version 23.1.3"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!7, !7, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = !{!14, !6, i64 0}
!14 = !{!"node", !6, i64 0, !15, i64 8}
!15 = !{!"p1 _ZTS4node", !16, i64 0}
!16 = !{!"any pointer", !7, i64 0}
!17 = !{!14, !15, i64 8}
!18 = distinct !{!18, !11, !12}
!19 = !{!6, !6, i64 0}
!20 = distinct !{!20, !11, !12}
