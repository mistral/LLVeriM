; ModuleID = 'src/strings.c'
source_filename = "src/strings.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.buf = private unnamed_addr constant [32 x i8] c"differential\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00", align 16
@.str = private unnamed_addr constant [13 x i8] c"%s %u %d %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #0 {
entry:
  %buf = alloca [32 x i8], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %buf) #4
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 16 dereferenceable(32) %buf, ptr noundef nonnull align 16 dereferenceable(32) @__const.main.buf, i64 32, i1 false)
  %0 = load i8, ptr %buf, align 16, !tbaa !9
  %arrayidx2.i = getelementptr inbounds nuw i8, ptr %buf, i64 11
  %1 = load i8, ptr %arrayidx2.i, align 1, !tbaa !9
  store i8 %1, ptr %buf, align 16, !tbaa !9
  store i8 %0, ptr %arrayidx2.i, align 1, !tbaa !9
  %arrayidx.i.1 = getelementptr inbounds nuw i8, ptr %buf, i64 1
  %2 = load i8, ptr %arrayidx.i.1, align 1, !tbaa !9
  %arrayidx2.i.1 = getelementptr inbounds nuw i8, ptr %buf, i64 10
  %3 = load i8, ptr %arrayidx2.i.1, align 2, !tbaa !9
  store i8 %3, ptr %arrayidx.i.1, align 1, !tbaa !9
  store i8 %2, ptr %arrayidx2.i.1, align 2, !tbaa !9
  %arrayidx.i.2 = getelementptr inbounds nuw i8, ptr %buf, i64 2
  %4 = load i8, ptr %arrayidx.i.2, align 2, !tbaa !9
  %arrayidx2.i.2 = getelementptr inbounds nuw i8, ptr %buf, i64 9
  %5 = load i8, ptr %arrayidx2.i.2, align 1, !tbaa !9
  store i8 %5, ptr %arrayidx.i.2, align 2, !tbaa !9
  store i8 %4, ptr %arrayidx2.i.2, align 1, !tbaa !9
  %arrayidx.i.3 = getelementptr inbounds nuw i8, ptr %buf, i64 3
  %6 = load i8, ptr %arrayidx.i.3, align 1, !tbaa !9
  %arrayidx2.i.3 = getelementptr inbounds nuw i8, ptr %buf, i64 8
  %7 = load i8, ptr %arrayidx2.i.3, align 8, !tbaa !9
  store i8 %7, ptr %arrayidx.i.3, align 1, !tbaa !9
  store i8 %6, ptr %arrayidx2.i.3, align 8, !tbaa !9
  %arrayidx.i.4 = getelementptr inbounds nuw i8, ptr %buf, i64 4
  %8 = load i8, ptr %arrayidx.i.4, align 4, !tbaa !9
  %arrayidx2.i.4 = getelementptr inbounds nuw i8, ptr %buf, i64 7
  %9 = load i8, ptr %arrayidx2.i.4, align 1, !tbaa !9
  store i8 %9, ptr %arrayidx.i.4, align 4, !tbaa !9
  store i8 %8, ptr %arrayidx2.i.4, align 1, !tbaa !9
  %arrayidx.i.5 = getelementptr inbounds nuw i8, ptr %buf, i64 5
  %10 = load i8, ptr %arrayidx.i.5, align 1, !tbaa !9
  %arrayidx2.i.5 = getelementptr inbounds nuw i8, ptr %buf, i64 6
  %11 = load i8, ptr %arrayidx2.i.5, align 2, !tbaa !9
  store i8 %11, ptr %arrayidx.i.5, align 1, !tbaa !9
  store i8 %10, ptr %arrayidx2.i.5, align 2, !tbaa !9
  %strlen.i = call i64 @strlen(ptr noundef nonnull readonly dereferenceable(1) %buf)
  %conv = trunc i64 %strlen.i to i32
  %call6 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, ptr noundef nonnull %buf, i32 noundef %conv, i32 noundef 1, i32 noundef 0)
  %strlen.i23 = call i64 @strlen(ptr noundef nonnull readonly dereferenceable(1) %buf)
  %conv9 = trunc i64 %strlen.i23 to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %buf) #4
  ret i32 %conv9
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: read)
declare i64 @strlen(ptr captures(none)) local_unnamed_addr #3

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nofree nosync nounwind willreturn memory(argmem: read) }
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
