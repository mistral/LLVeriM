; ModuleID = 'src/refcount_release.c'
source_filename = "src/refcount_release.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@o = dso_local local_unnamed_addr global ptr null, align 8
@result = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress nounwind willreturn uwtable
define dso_local noalias noundef ptr @t0(ptr nofree readnone captures(none) %x) #0 {
entry:
  %0 = load ptr, ptr @o, align 8, !tbaa !9
  store i32 1, ptr %0, align 4, !tbaa !12
  %rc.i = getelementptr inbounds nuw i8, ptr %0, i64 8
  %1 = atomicrmw sub ptr %rc.i, i32 1 release, align 4
  %cmp.i = icmp eq i32 %1, 1
  br i1 %cmp.i, label %if.then.i, label %drop.exit

if.then.i:                                        ; preds = %entry
  fence acquire
  %2 = load ptr, ptr @o, align 8, !tbaa !9
  %3 = load i32, ptr %2, align 4, !tbaa !12
  %b.i = getelementptr inbounds nuw i8, ptr %2, i64 4
  %4 = load i32, ptr %b.i, align 4, !tbaa !14
  %add.i = add nsw i32 %4, %3
  store i32 %add.i, ptr @result, align 4, !tbaa !15
  tail call void @free(ptr noundef %2)
  br label %drop.exit

drop.exit:                                        ; preds = %entry, %if.then.i
  ret ptr null
}

; Function Attrs: mustprogress nounwind willreturn uwtable
define dso_local noalias noundef ptr @t1(ptr nofree readnone captures(none) %x) #0 {
entry:
  %0 = load ptr, ptr @o, align 8, !tbaa !9
  %b = getelementptr inbounds nuw i8, ptr %0, i64 4
  store i32 2, ptr %b, align 4, !tbaa !14
  %rc.i = getelementptr inbounds nuw i8, ptr %0, i64 8
  %1 = atomicrmw sub ptr %rc.i, i32 1 release, align 4
  %cmp.i = icmp eq i32 %1, 1
  br i1 %cmp.i, label %if.then.i, label %drop.exit

if.then.i:                                        ; preds = %entry
  fence acquire
  %2 = load ptr, ptr @o, align 8, !tbaa !9
  %3 = load i32, ptr %2, align 4, !tbaa !12
  %b.i = getelementptr inbounds nuw i8, ptr %2, i64 4
  %4 = load i32, ptr %b.i, align 4, !tbaa !14
  %add.i = add nsw i32 %4, %3
  store i32 %add.i, ptr @result, align 4, !tbaa !15
  tail call void @free(ptr noundef %2)
  br label %drop.exit

drop.exit:                                        ; preds = %entry, %if.then.i
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %a1 = alloca i64, align 8
  %b2 = alloca i64, align 8
  %call = tail call dereferenceable_or_null(12) ptr @malloc(i64 noundef 12) #6
  store ptr %call, ptr @o, align 8, !tbaa !9
  store i32 0, ptr %call, align 4, !tbaa !12
  %b = getelementptr inbounds nuw i8, ptr %call, i64 4
  store i32 0, ptr %b, align 4, !tbaa !14
  %rc = getelementptr inbounds nuw i8, ptr %call, i64 8
  store i32 2, ptr %rc, align 4, !tbaa !16
  call void @llvm.lifetime.start.p0(ptr nonnull %a1) #7
  call void @llvm.lifetime.start.p0(ptr nonnull %b2) #7
  %call3 = call i32 @pthread_create(ptr noundef nonnull %a1, ptr noundef null, ptr noundef nonnull @t0, ptr noundef null) #7
  %call4 = call i32 @pthread_create(ptr noundef nonnull %b2, ptr noundef null, ptr noundef nonnull @t1, ptr noundef null) #7
  %0 = load i64, ptr %a1, align 8, !tbaa !17
  %call5 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #7
  %1 = load i64, ptr %b2, align 8, !tbaa !17
  %call6 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #7
  %2 = load i32, ptr @result, align 4, !tbaa !15
  call void @llvm.lifetime.end.p0(ptr nonnull %b2) #7
  call void @llvm.lifetime.end.p0(ptr nonnull %a1) #7
  ret i32 %2
}

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #3

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #4

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #3

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #5

attributes #0 = { mustprogress nounwind willreturn uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #4 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { allocsize(0) }
attributes #7 = { nounwind }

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
!10 = !{!"p1 _ZTS3obj", !11, i64 0}
!11 = !{!"any pointer", !7, i64 0}
!12 = !{!13, !6, i64 0}
!13 = !{!"obj", !6, i64 0, !6, i64 4, !6, i64 8}
!14 = !{!13, !6, i64 4}
!15 = !{!6, !6, i64 0}
!16 = !{!13, !6, i64 8}
!17 = !{!18, !18, i64 0}
!18 = !{!"long", !7, i64 0}
