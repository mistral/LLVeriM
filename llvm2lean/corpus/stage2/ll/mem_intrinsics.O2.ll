; ModuleID = 'src/mem_intrinsics.c'
source_filename = "src/mem_intrinsics.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [10 x i8] c"%u %d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca [64 x i8], align 16
  %b = alloca [64 x i8], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  call void @llvm.memset.p0.i64(ptr noundef nonnull align 16 dereferenceable(64) %a, i8 -85, i64 64, i1 false)
  %0 = getelementptr inbounds nuw i8, ptr %b, i64 16
  store <16 x i8> <i8 0, i8 1, i8 2, i8 3, i8 4, i8 5, i8 6, i8 7, i8 8, i8 9, i8 10, i8 11, i8 12, i8 13, i8 14, i8 15>, ptr %b, align 16, !tbaa !9
  store <16 x i8> <i8 16, i8 17, i8 18, i8 19, i8 20, i8 21, i8 22, i8 23, i8 24, i8 25, i8 26, i8 27, i8 28, i8 29, i8 30, i8 31>, ptr %0, align 16, !tbaa !9
  %1 = getelementptr inbounds nuw i8, ptr %b, i64 32
  %2 = getelementptr inbounds nuw i8, ptr %b, i64 48
  store <16 x i8> <i8 32, i8 33, i8 34, i8 35, i8 36, i8 37, i8 38, i8 39, i8 40, i8 41, i8 42, i8 43, i8 44, i8 45, i8 46, i8 47>, ptr %1, align 16, !tbaa !9
  store <16 x i8> <i8 48, i8 49, i8 50, i8 51, i8 52, i8 53, i8 54, i8 55, i8 56, i8 57, i8 58, i8 59, i8 60, i8 61, i8 62, i8 63>, ptr %2, align 16, !tbaa !9
  %add.ptr = getelementptr inbounds nuw i8, ptr %a, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(16) %add.ptr, ptr noundef nonnull align 16 dereferenceable(16) %b, i64 16, i1 false)
  %add.ptr4 = getelementptr inbounds nuw i8, ptr %b, i64 4
  call void @llvm.memmove.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(32) %add.ptr4, ptr noundef nonnull align 16 dereferenceable(32) %b, i64 32, i1 false)
  br label %for.body11

for.cond.cleanup10:                               ; preds = %for.body11
  %arrayidx22 = getelementptr inbounds nuw i8, ptr %a, i64 23
  %3 = load i8, ptr %arrayidx22, align 1, !tbaa !9
  %conv23 = zext i8 %3 to i32
  %arrayidx24 = getelementptr inbounds nuw i8, ptr %b, i64 35
  %4 = load i8, ptr %arrayidx24, align 1, !tbaa !9
  %conv25 = zext i8 %4 to i32
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add18.3, i32 noundef %conv23, i32 noundef %conv25)
  %and = and i32 %add18.3, 127
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %and

for.body11:                                       ; preds = %for.body11, %entry
  %indvars.iv38 = phi i64 [ 0, %entry ], [ %indvars.iv.next39.3, %for.body11 ]
  %s.035 = phi i32 [ 0, %entry ], [ %add18.3, %for.body11 ]
  %mul = mul i32 %s.035, 7
  %arrayidx13 = getelementptr inbounds nuw i8, ptr %a, i64 %indvars.iv38
  %5 = load i8, ptr %arrayidx13, align 4, !tbaa !9
  %conv14 = zext i8 %5 to i32
  %add = add i32 %mul, %conv14
  %arrayidx16 = getelementptr inbounds nuw i8, ptr %b, i64 %indvars.iv38
  %6 = load i8, ptr %arrayidx16, align 4, !tbaa !9
  %conv17 = zext i8 %6 to i32
  %add18 = add i32 %add, %conv17
  %indvars.iv.next39 = or disjoint i64 %indvars.iv38, 1
  %mul.1 = mul i32 %add18, 7
  %arrayidx13.1 = getelementptr inbounds nuw i8, ptr %a, i64 %indvars.iv.next39
  %7 = load i8, ptr %arrayidx13.1, align 1, !tbaa !9
  %conv14.1 = zext i8 %7 to i32
  %add.1 = add i32 %mul.1, %conv14.1
  %arrayidx16.1 = getelementptr inbounds nuw i8, ptr %b, i64 %indvars.iv.next39
  %8 = load i8, ptr %arrayidx16.1, align 1, !tbaa !9
  %conv17.1 = zext i8 %8 to i32
  %add18.1 = add i32 %add.1, %conv17.1
  %indvars.iv.next39.1 = or disjoint i64 %indvars.iv38, 2
  %mul.2 = mul i32 %add18.1, 7
  %arrayidx13.2 = getelementptr inbounds nuw i8, ptr %a, i64 %indvars.iv.next39.1
  %9 = load i8, ptr %arrayidx13.2, align 2, !tbaa !9
  %conv14.2 = zext i8 %9 to i32
  %add.2 = add i32 %mul.2, %conv14.2
  %arrayidx16.2 = getelementptr inbounds nuw i8, ptr %b, i64 %indvars.iv.next39.1
  %10 = load i8, ptr %arrayidx16.2, align 2, !tbaa !9
  %conv17.2 = zext i8 %10 to i32
  %add18.2 = add i32 %add.2, %conv17.2
  %indvars.iv.next39.2 = or disjoint i64 %indvars.iv38, 3
  %mul.3 = mul i32 %add18.2, 7
  %arrayidx13.3 = getelementptr inbounds nuw i8, ptr %a, i64 %indvars.iv.next39.2
  %11 = load i8, ptr %arrayidx13.3, align 1, !tbaa !9
  %conv14.3 = zext i8 %11 to i32
  %add.3 = add i32 %mul.3, %conv14.3
  %arrayidx16.3 = getelementptr inbounds nuw i8, ptr %b, i64 %indvars.iv.next39.2
  %12 = load i8, ptr %arrayidx16.3, align 1, !tbaa !9
  %conv17.3 = zext i8 %12 to i32
  %add18.3 = add i32 %add.3, %conv17.3
  %indvars.iv.next39.3 = add nuw nsw i64 %indvars.iv38, 4
  %exitcond41.not.3 = icmp eq i64 %indvars.iv.next39.3, 64
  br i1 %exitcond41.not.3, label %for.cond.cleanup10, label %for.body11, !llvm.loop !10
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memmove.p0.p0.i64(ptr writeonly captures(none), ptr readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!7, !7, i64 0}
!10 = distinct !{!10, !11}
!11 = !{!"llvm.loop.mustprogress"}
