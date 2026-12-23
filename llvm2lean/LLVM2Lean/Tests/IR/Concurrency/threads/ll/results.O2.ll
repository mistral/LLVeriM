; ModuleID = 'src/results.c'
source_filename = "src/results.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@ids = dso_local global [4 x i32] zeroinitializer, align 16
@.str = private unnamed_addr constant [16 x i8] c"thread %d: %ld\0A\00", align 1
@results = dso_local local_unnamed_addr global [4 x i64] zeroinitializer, align 16
@.str.1 = private unnamed_addr constant [11 x i8] c"total %ld\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local range(i32 -255, 256) i32 @main() local_unnamed_addr #0 {
entry:
  %ts = alloca [4 x i64], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %ts) #6
  store i32 0, ptr @ids, align 16, !tbaa !9
  %call = call i32 @pthread_create(ptr noundef nonnull %ts, ptr noundef null, ptr noundef nonnull @work, ptr noundef nonnull @ids) #6
  store i32 1, ptr getelementptr inbounds nuw (i8, ptr @ids, i64 4), align 4, !tbaa !9
  %arrayidx2.1 = getelementptr inbounds nuw i8, ptr %ts, i64 8
  %call.1 = call i32 @pthread_create(ptr noundef nonnull %arrayidx2.1, ptr noundef null, ptr noundef nonnull @work, ptr noundef nonnull getelementptr inbounds nuw (i8, ptr @ids, i64 4)) #6
  store i32 2, ptr getelementptr inbounds nuw (i8, ptr @ids, i64 8), align 8, !tbaa !9
  %arrayidx2.2 = getelementptr inbounds nuw i8, ptr %ts, i64 16
  %call.2 = call i32 @pthread_create(ptr noundef nonnull %arrayidx2.2, ptr noundef null, ptr noundef nonnull @work, ptr noundef nonnull getelementptr inbounds nuw (i8, ptr @ids, i64 8)) #6
  store i32 3, ptr getelementptr inbounds nuw (i8, ptr @ids, i64 12), align 4, !tbaa !9
  %arrayidx2.3 = getelementptr inbounds nuw i8, ptr %ts, i64 24
  %call.3 = call i32 @pthread_create(ptr noundef nonnull %arrayidx2.3, ptr noundef null, ptr noundef nonnull @work, ptr noundef nonnull getelementptr inbounds nuw (i8, ptr @ids, i64 12)) #6
  %0 = load i64, ptr %ts, align 16, !tbaa !10
  %call12 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #6
  %1 = load i64, ptr @results, align 16, !tbaa !10
  %call15 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 0, i64 noundef %1)
  %2 = load i64, ptr @results, align 16, !tbaa !10
  %3 = load i64, ptr %arrayidx2.1, align 8, !tbaa !10
  %call12.1 = call i32 @pthread_join(i64 noundef %3, ptr noundef null) #6
  %4 = load i64, ptr getelementptr inbounds nuw (i8, ptr @results, i64 8), align 8, !tbaa !10
  %call15.1 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 1, i64 noundef %4)
  %5 = load i64, ptr getelementptr inbounds nuw (i8, ptr @results, i64 8), align 8, !tbaa !10
  %add.1 = add nsw i64 %5, %2
  %6 = load i64, ptr %arrayidx2.2, align 16, !tbaa !10
  %call12.2 = call i32 @pthread_join(i64 noundef %6, ptr noundef null) #6
  %7 = load i64, ptr getelementptr inbounds nuw (i8, ptr @results, i64 16), align 16, !tbaa !10
  %call15.2 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 2, i64 noundef %7)
  %8 = load i64, ptr getelementptr inbounds nuw (i8, ptr @results, i64 16), align 16, !tbaa !10
  %add.2 = add nsw i64 %8, %add.1
  %9 = load i64, ptr %arrayidx2.3, align 8, !tbaa !10
  %call12.3 = call i32 @pthread_join(i64 noundef %9, ptr noundef null) #6
  %10 = load i64, ptr getelementptr inbounds nuw (i8, ptr @results, i64 24), align 8, !tbaa !10
  %call15.3 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 3, i64 noundef %10)
  %11 = load i64, ptr getelementptr inbounds nuw (i8, ptr @results, i64 24), align 8, !tbaa !10
  %add.3 = add nsw i64 %11, %add.2
  %call21 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i64 noundef %add.3)
  %rem = srem i64 %add.3, 256
  %conv = trunc nsw i64 %rem to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %ts) #6
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) uwtable
define internal noalias noundef ptr @work(ptr nofree noundef readonly captures(none) %p) #3 {
entry:
  %0 = load i32, ptr %p, align 4, !tbaa !9
  %mul = mul i32 %0, 50
  %cmp11 = icmp slt i32 %mul, 2147483598
  br i1 %cmp11, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %mul1 = add nsw i32 %mul, 50
  %1 = sext i32 %mul to i64
  %2 = mul nsw i64 %1, %1
  %3 = add nsw i64 %1, 2
  %4 = mul nsw i64 %3, %1
  %5 = or disjoint i64 %4, 1
  %6 = or disjoint i32 %mul, 1
  %smax = tail call i32 @llvm.smax.i32(i32 %mul1, i32 %6)
  %7 = xor i32 %mul, -1
  %8 = add i32 %smax, %7
  %9 = zext i32 %8 to i64
  %10 = mul i64 %5, %9
  %11 = add i64 %2, %10
  %12 = shl nsw i64 %1, 1
  %13 = or disjoint i64 %12, 3
  %14 = zext i32 %8 to i65
  %15 = add nsw i32 %smax, -2
  %16 = sub i32 %15, %mul
  %17 = zext i32 %16 to i65
  %18 = mul nuw nsw i65 %14, %17
  %19 = lshr i65 %18, 1
  %20 = trunc nuw nsw i65 %19 to i64
  %21 = mul i64 %13, %20
  %22 = add i64 %11, %21
  %23 = add nsw i32 %smax, -3
  %24 = sub i32 %23, %mul
  %25 = zext i32 %24 to i65
  %26 = mul i65 %18, %25
  %27 = lshr i65 %26, 1
  %28 = trunc nuw i65 %27 to i64
  %29 = mul i64 %28, 6148914691236517206
  %30 = add i64 %22, %29
  br label %for.cond.cleanup

for.cond.cleanup:                                 ; preds = %for.body.preheader, %entry
  %s.0.lcssa = phi i64 [ 0, %entry ], [ %30, %for.body.preheader ]
  %idxprom = sext i32 %0 to i64
  %arrayidx = getelementptr inbounds [8 x i8], ptr @results, i64 %idxprom
  store i64 %s.0.lcssa, ptr %arrayidx, align 8, !tbaa !10
  ret ptr null
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #5

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #6 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"Homebrew clang version 23.1.5"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!6, !6, i64 0}
!10 = !{!11, !11, i64 0}
!11 = !{!"long", !7, i64 0}
