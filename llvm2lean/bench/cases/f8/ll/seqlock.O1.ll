; ModuleID = 'src/seqlock.c'
source_filename = "src/seqlock.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@seq = dso_local local_unnamed_addr global i32 0, align 4
@d0 = dso_local local_unnamed_addr global i32 0, align 4
@d1 = dso_local local_unnamed_addr global i32 0, align 4
@ra = dso_local local_unnamed_addr global i32 0, align 4
@rb = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @writer(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic i32, ptr @seq monotonic, align 4
  %add = add nsw i32 %0, 1
  store atomic i32 %add, ptr @seq monotonic, align 4
  fence release
  store atomic i32 1, ptr @d0 monotonic, align 4
  store atomic i32 1, ptr @d1 monotonic, align 4
  %add4 = add nsw i32 %0, 2
  store atomic i32 %add4, ptr @seq release, align 4
  ret ptr null
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: norecurse nounwind uwtable
define dso_local noalias noundef ptr @reader(ptr nofree readnone captures(none) %a) #2 {
entry:
  br label %do.body

do.body:                                          ; preds = %do.body, %entry
  %0 = load atomic i32, ptr @seq acquire, align 4
  %1 = load atomic i32, ptr @d0 monotonic, align 4
  %2 = load atomic i32, ptr @d1 monotonic, align 4
  fence acquire
  %3 = load atomic i32, ptr @seq monotonic, align 4
  %tobool = trunc i32 %0 to i1
  %cmp = icmp ne i32 %0, %3
  %4 = select i1 %tobool, i1 true, i1 %cmp
  br i1 %4, label %do.body, label %do.end, !llvm.loop !9

do.end:                                           ; preds = %do.body
  store i32 %1, ptr @ra, align 4, !tbaa !12
  store i32 %2, ptr @rb, align 4, !tbaa !12
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #3 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #5
  %call = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @writer, ptr noundef null) #5
  %call1 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @reader, ptr noundef null) #5
  %0 = load i64, ptr %a, align 8, !tbaa !13
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #5
  %1 = load i64, ptr %b, align 8, !tbaa !13
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #5
  %2 = load i32, ptr @ra, align 4, !tbaa !12
  %3 = load i32, ptr @rb, align 4, !tbaa !12
  %mul = shl nsw i32 %3, 1
  %add = add nsw i32 %mul, %2
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #5
  ret i32 %add
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #4

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #4

attributes #0 = { mustprogress norecurse nounwind willreturn uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { norecurse nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind }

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
!9 = distinct !{!9, !10, !11}
!10 = !{!"llvm.loop.mustprogress"}
!11 = !{!"llvm.loop.unroll.disable"}
!12 = !{!6, !6, i64 0}
!13 = !{!14, !14, i64 0}
!14 = !{!"long", !7, i64 0}
