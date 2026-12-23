; ModuleID = 'src/unbounded_rec.c'
source_filename = "src/unbounded_rec.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree noinline nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @depth(i32 noundef %n, ptr nofree noundef readonly captures(none) %p) local_unnamed_addr #0 {
entry:
  %local = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %local) #3
  store i32 %n, ptr %local, align 4, !tbaa !9
  %add = add i32 %n, 1
  %call = call i32 @depth(i32 noundef %add, ptr noundef nonnull %local)
  %0 = load i32, ptr %p, align 4, !tbaa !9
  %add1 = add i32 %0, %call
  call void @llvm.lifetime.end.p0(ptr nonnull %local) #3
  ret i32 %add1
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define dso_local i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #2 {
entry:
  %z = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %z) #3
  store i32 %argc, ptr %z, align 4, !tbaa !9
  %call = call i32 @depth(i32 noundef 0, ptr noundef nonnull %z)
  call void @llvm.lifetime.end.p0(ptr nonnull %z) #3
  ret i32 %call
}

attributes #0 = { nofree noinline nosync nounwind memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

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
