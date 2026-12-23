; ModuleID = 'src/ptr_arith.c'
source_filename = "src/ptr_arith.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [21 x i8] c"%d %ld %d %d %ld %d\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %a = alloca [10 x i32], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %a) #3
  br label %for.body

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.body ]
  %0 = mul nuw nsw i64 %indvars.iv, %indvars.iv
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %1 = trunc nuw i64 %0 to i32
  store i32 %1, ptr %arrayidx, align 4, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 10
  br i1 %exitcond.not, label %while.body, label %for.body, !llvm.loop !10

while.body:                                       ; preds = %for.body, %while.body
  %p.0.idx28 = phi i64 [ %p.0.add, %while.body ], [ 0, %for.body ]
  %sum.027 = phi i32 [ %add, %while.body ], [ 0, %for.body ]
  %p.0.ptr = getelementptr inbounds nuw i8, ptr %a, i64 %p.0.idx28
  %p.0.add = add nuw nsw i64 %p.0.idx28, 4
  %2 = load i32, ptr %p.0.ptr, align 4, !tbaa !9
  %add = add nsw i32 %2, %sum.027
  %cmp2.not = icmp eq i64 %p.0.add, 40
  br i1 %cmp2.not, label %while.end, label %while.body, !llvm.loop !13

while.end:                                        ; preds = %while.body
  %add.ptr5 = getelementptr inbounds nuw i8, ptr %a, i64 12
  %add.ptr7 = getelementptr inbounds nuw i8, ptr %a, i64 8
  %3 = load i32, ptr %add.ptr5, align 4, !tbaa !9
  %4 = load i32, ptr %add.ptr7, align 8, !tbaa !9
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %add, i64 noundef 10, i32 noundef %3, i32 noundef %4, i64 noundef 4, i32 noundef 4)
  %add14 = add nsw i32 %3, %add
  %and = and i32 %add14, 127
  call void @llvm.lifetime.end.p0(ptr nonnull %a) #3
  ret i32 %and
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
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
!10 = distinct !{!10, !11, !12}
!11 = !{!"llvm.loop.mustprogress"}
!12 = !{!"llvm.loop.unroll.disable"}
!13 = distinct !{!13, !11, !12}
