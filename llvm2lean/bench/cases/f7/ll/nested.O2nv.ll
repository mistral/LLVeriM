; ModuleID = 'src/nested.c'
source_filename = "src/nested.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [5 x i8] c"%ld\0A\00", align 1

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %t = alloca i64, align 8
  %r = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %t) #6
  call void @llvm.lifetime.start.p0(ptr nonnull %r) #6
  %call.i = call i32 @pthread_create(ptr noundef nonnull %t, ptr noundef null, ptr noundef nonnull @mid, ptr noundef nonnull inttoptr (i64 5 to ptr)) #6
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #7
  unreachable

create_thread.exit:                               ; preds = %entry
  %0 = load i64, ptr %t, align 8, !tbaa !9
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef nonnull %r) #6
  %1 = load ptr, ptr %r, align 8, !tbaa !11
  %2 = ptrtoint ptr %1 to i64
  %call1 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i64 noundef %2)
  %3 = load ptr, ptr %r, align 8, !tbaa !11
  %4 = ptrtoint ptr %3 to i64
  %conv = trunc i64 %4 to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %r) #6
  call void @llvm.lifetime.end.p0(ptr nonnull %t) #6
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define internal ptr @mid(ptr noundef %p) #0 {
entry:
  %t = alloca i64, align 8
  %r = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %t) #6
  call void @llvm.lifetime.start.p0(ptr nonnull %r) #6
  %call.i = call i32 @pthread_create(ptr noundef nonnull %t, ptr noundef null, ptr noundef nonnull @leaf, ptr noundef %p) #6
  %cmp.not.i = icmp eq i32 %call.i, 0
  br i1 %cmp.not.i, label %create_thread.exit, label %if.then.i

if.then.i:                                        ; preds = %entry
  call void @abort() #7
  unreachable

create_thread.exit:                               ; preds = %entry
  %0 = load i64, ptr %t, align 8, !tbaa !9
  %call = call i32 @pthread_join(i64 noundef %0, ptr noundef nonnull %r) #6
  %1 = load ptr, ptr %r, align 8, !tbaa !11
  %2 = ptrtoint ptr %1 to i64
  %add = add nsw i64 %2, 1
  %3 = inttoptr i64 %add to ptr
  call void @llvm.lifetime.end.p0(ptr nonnull %r) #6
  call void @llvm.lifetime.end.p0(ptr nonnull %t) #6
  ret ptr %3
}

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #2

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #4

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define internal ptr @leaf(ptr noundef %p) #5 {
entry:
  %0 = ptrtoint ptr %p to i64
  %mul = mul nsw i64 %0, 3
  %1 = inttoptr i64 %mul to ptr
  ret ptr %1
}

attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nounwind }
attributes #7 = { noreturn nounwind }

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
!9 = !{!10, !10, i64 0}
!10 = !{!"long", !7, i64 0}
!11 = !{!12, !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
