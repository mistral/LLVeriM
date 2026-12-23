; ModuleID = 'src/arena.c'
source_filename = "src/arena.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.Arena = type { ptr, i64, i64 }

@.str = private unnamed_addr constant [25 x i8] c"aligned=%d v=%d used=%d\0A\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local ptr @arena_alloc(ptr nofree noundef captures(none) %a, i64 noundef %size, i64 noundef %align) local_unnamed_addr #0 {
entry:
  %0 = load ptr, ptr %a, align 8, !tbaa !9
  %off = getelementptr inbounds nuw i8, ptr %a, i64 8
  %1 = load i64, ptr %off, align 8, !tbaa !14
  %add.ptr = getelementptr inbounds nuw i8, ptr %0, i64 %1
  %2 = ptrtoint ptr %add.ptr to i64
  %sub = sub i64 0, %2
  %sub1 = add i64 %align, -1
  %and = and i64 %sub1, %sub
  %add = add i64 %1, %size
  %add3 = add i64 %add, %and
  %cap = getelementptr inbounds nuw i8, ptr %a, i64 16
  %3 = load i64, ptr %cap, align 8, !tbaa !15
  %cmp = icmp ugt i64 %add3, %3
  br i1 %cmp, label %cleanup, label %if.end

if.end:                                           ; preds = %entry
  %add.ptr7 = getelementptr inbounds nuw i8, ptr %add.ptr, i64 %and
  %add8 = add i64 %1, %size
  %add10 = add i64 %add8, %and
  store i64 %add10, ptr %off, align 8, !tbaa !14
  br label %cleanup

cleanup:                                          ; preds = %entry, %if.end
  %retval.0 = phi ptr [ %add.ptr7, %if.end ], [ null, %entry ]
  ret ptr %retval.0
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nounwind uwtable
define dso_local range(i32 -73, 186) i32 @main() local_unnamed_addr #2 {
entry:
  %a = alloca %struct.Arena, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #7
  %cap = getelementptr inbounds nuw i8, ptr %a, i64 16
  store i64 64, ptr %cap, align 8, !tbaa !15
  %off = getelementptr inbounds nuw i8, ptr %a, i64 8
  store i64 0, ptr %off, align 8, !tbaa !14
  %call = tail call dereferenceable_or_null(64) ptr @malloc(i64 noundef 64) #8
  store ptr %call, ptr %a, align 8, !tbaa !9
  %tobool.not = icmp eq ptr %call, null
  br i1 %tobool.not, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  tail call void @abort() #9
  unreachable

if.end:                                           ; preds = %entry
  %call2 = call ptr @arena_alloc(ptr noundef nonnull %a, i64 noundef 1, i64 noundef 1)
  store i8 7, ptr %call2, align 1, !tbaa !16
  %call3 = call ptr @arena_alloc(ptr noundef nonnull %a, i64 noundef 8, i64 noundef 8)
  store double 2.500000e+00, ptr %call3, align 8, !tbaa !17
  %call4 = call ptr @arena_alloc(ptr noundef nonnull %a, i64 noundef 4, i64 noundef 4)
  store i32 40, ptr %call4, align 4, !tbaa !19
  %call5 = call ptr @arena_alloc(ptr noundef nonnull %a, i64 noundef 8, i64 noundef 8)
  store i64 1000, ptr %call5, align 8, !tbaa !20
  %0 = load i8, ptr %call2, align 1, !tbaa !16
  %conv13 = sext i8 %0 to i32
  %add18 = add nsw i32 %conv13, 55
  %1 = load i64, ptr %off, align 8, !tbaa !14
  %conv20 = trunc i64 %1 to i32
  %2 = load ptr, ptr %a, align 8, !tbaa !9
  tail call void @free(ptr noundef %2)
  %call22 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 3, i32 noundef %add18, i32 noundef %conv20)
  %add23 = add nsw i32 %conv13, 58
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #7
  ret i32 %add23
}

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #3

; Function Attrs: cold nofree noreturn nounwind
declare void @abort() local_unnamed_addr #4

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #5

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #6

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { cold nofree noreturn nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nounwind }
attributes #8 = { allocsize(0) }
attributes #9 = { noreturn nounwind }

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
!9 = !{!10, !11, i64 0}
!10 = !{!"Arena", !11, i64 0, !13, i64 8, !13, i64 16}
!11 = !{!"p1 omnipotent char", !12, i64 0}
!12 = !{!"any pointer", !7, i64 0}
!13 = !{!"long", !7, i64 0}
!14 = !{!10, !13, i64 8}
!15 = !{!10, !13, i64 16}
!16 = !{!7, !7, i64 0}
!17 = !{!18, !18, i64 0}
!18 = !{!"double", !7, i64 0}
!19 = !{!6, !6, i64 0}
!20 = !{!21, !21, i64 0}
!21 = !{!"long long", !7, i64 0}
