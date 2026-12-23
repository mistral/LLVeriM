; ModuleID = 'src/iriw_ra.c'
source_filename = "src/iriw_ra.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local local_unnamed_addr global i32 0, align 4
@y = dso_local local_unnamed_addr global i32 0, align 4
@r0 = dso_local local_unnamed_addr global i32 0, align 4
@r1 = dso_local local_unnamed_addr global i32 0, align 4
@r2 = dso_local local_unnamed_addr global i32 0, align 4
@r3 = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @w0(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @x release, align 4
  ret ptr null
}

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @w1(ptr nofree readnone captures(none) %a) #0 {
entry:
  store atomic i32 1, ptr @y release, align 4
  ret ptr null
}

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @rd0(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic i32, ptr @x acquire, align 4
  store i32 %0, ptr @r0, align 4, !tbaa !9
  %1 = load atomic i32, ptr @y acquire, align 4
  store i32 %1, ptr @r1, align 4, !tbaa !9
  ret ptr null
}

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @rd1(ptr nofree readnone captures(none) %a) #0 {
entry:
  %0 = load atomic i32, ptr @y acquire, align 4
  store i32 %0, ptr @r2, align 4, !tbaa !9
  %1 = load atomic i32, ptr @x acquire, align 4
  store i32 %1, ptr @r3, align 4, !tbaa !9
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %c = alloca i64, align 8
  %d = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %c) #4
  call void @llvm.lifetime.start.p0(ptr nonnull %d) #4
  %call = call i32 @pthread_create(ptr noundef nonnull %a, ptr noundef null, ptr noundef nonnull @w0, ptr noundef null) #4
  %call1 = call i32 @pthread_create(ptr noundef nonnull %b, ptr noundef null, ptr noundef nonnull @w1, ptr noundef null) #4
  %call2 = call i32 @pthread_create(ptr noundef nonnull %c, ptr noundef null, ptr noundef nonnull @rd0, ptr noundef null) #4
  %call3 = call i32 @pthread_create(ptr noundef nonnull %d, ptr noundef null, ptr noundef nonnull @rd1, ptr noundef null) #4
  %0 = load i64, ptr %a, align 8, !tbaa !10
  %call4 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #4
  %1 = load i64, ptr %b, align 8, !tbaa !10
  %call5 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #4
  %2 = load i64, ptr %c, align 8, !tbaa !10
  %call6 = call i32 @pthread_join(i64 noundef %2, ptr noundef null) #4
  %3 = load i64, ptr %d, align 8, !tbaa !10
  %call7 = call i32 @pthread_join(i64 noundef %3, ptr noundef null) #4
  %4 = load i32, ptr @r0, align 4, !tbaa !9
  %5 = load i32, ptr @r1, align 4, !tbaa !9
  %mul = shl nsw i32 %5, 1
  %add = add nsw i32 %mul, %4
  %6 = load i32, ptr @r2, align 4, !tbaa !9
  %mul8 = shl nsw i32 %6, 2
  %add9 = add nsw i32 %add, %mul8
  %7 = load i32, ptr @r3, align 4, !tbaa !9
  %mul10 = shl nsw i32 %7, 3
  %add11 = add nsw i32 %add9, %mul10
  call void @llvm.lifetime.end.p0(ptr nonnull %d) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %c) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %b) #4
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #4
  ret i32 %add11
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #3

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { mustprogress norecurse nounwind willreturn uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!9 = !{!6, !6, i64 0}
!10 = !{!11, !11, i64 0}
!11 = !{!"long", !7, i64 0}
