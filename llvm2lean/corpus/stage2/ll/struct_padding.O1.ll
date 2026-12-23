; ModuleID = 'src/struct_padding.c'
source_filename = "src/struct_padding.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.S = type { i8, i32, i8, double, i16 }

@__const.main.s = private unnamed_addr constant { i8, [3 x i8], i32, i8, [7 x i8], double, i16, [6 x i8] } { i8 97, [3 x i8] zeroinitializer, i32 42, i8 98, [7 x i8] zeroinitializer, double 1.500000e+00, i16 -3, [6 x i8] zeroinitializer }, align 8
@.str = private unnamed_addr constant [16 x i8] c"%u %u %u %u %u\0A\00", align 1
@.str.1 = private unnamed_addr constant [12 x i8] c"%d %d %lld\0A\00", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 128) i32 @main() local_unnamed_addr #0 {
entry:
  %arr = alloca [3 x %struct.S], align 16
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef 32, i32 noundef 4, i32 noundef 16, i32 noundef 24, i32 noundef 9)
  %call5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef 237, i32 noundef -3, i64 noundef 72623859790382856)
  call void @llvm.lifetime.start.p0(ptr nonnull %arr) #3
  store i8 97, ptr %arr, align 16, !tbaa !9
  %s.sroa.6.0.arr.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(3) %s.sroa.6.0.arr.sroa_idx, ptr noundef nonnull align 1 dereferenceable(3) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 1), i64 3, i1 false), !tbaa.struct !10
  %s.sroa.7.0.arr.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 4
  store i32 42, ptr %s.sroa.7.0.arr.sroa_idx, align 4, !tbaa !11
  %s.sroa.8.0.arr.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 8
  store i8 98, ptr %s.sroa.8.0.arr.sroa_idx, align 8, !tbaa !9
  %s.sroa.9.0.arr.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 9
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(15) %s.sroa.9.0.arr.sroa_idx, ptr noundef nonnull align 1 dereferenceable(15) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 9), i64 15, i1 false), !tbaa.struct !16
  %s.sroa.10.0.arr.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 24
  store i16 -3, ptr %s.sroa.10.0.arr.sroa_idx, align 8, !tbaa !14
  %s.sroa.11.0.arr.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 26
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 2 dereferenceable(6) %s.sroa.11.0.arr.sroa_idx, ptr noundef nonnull align 2 dereferenceable(6) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 26), i64 6, i1 false), !tbaa.struct !17
  %arrayinit.element = getelementptr inbounds nuw i8, ptr %arr, i64 32
  store i8 97, ptr %arrayinit.element, align 16, !tbaa !9
  %t.sroa.5.0.arrayinit.element.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 33
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(3) %t.sroa.5.0.arrayinit.element.sroa_idx, ptr noundef nonnull align 1 dereferenceable(3) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 1), i64 3, i1 false), !tbaa.struct !10
  %t.sroa.521.0.arrayinit.element.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 36
  store i32 42, ptr %t.sroa.521.0.arrayinit.element.sroa_idx, align 4, !tbaa !11
  %t.sroa.6.0.arrayinit.element.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 40
  store i8 98, ptr %t.sroa.6.0.arrayinit.element.sroa_idx, align 8, !tbaa !9
  %t.sroa.7.0.arrayinit.element.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 41
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(15) %t.sroa.7.0.arrayinit.element.sroa_idx, ptr noundef nonnull align 1 dereferenceable(15) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 9), i64 15, i1 false), !tbaa.struct !16
  %t.sroa.724.0.arrayinit.element.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 56
  store i16 -3, ptr %t.sroa.724.0.arrayinit.element.sroa_idx, align 8, !tbaa !14
  %t.sroa.8.0.arrayinit.element.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 58
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 2 dereferenceable(6) %t.sroa.8.0.arrayinit.element.sroa_idx, ptr noundef nonnull align 2 dereferenceable(6) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 26), i64 6, i1 false), !tbaa.struct !17
  %arrayinit.element6 = getelementptr inbounds nuw i8, ptr %arr, i64 64
  store i8 97, ptr %arrayinit.element6, align 16, !tbaa !9
  %s.sroa.6.0.arrayinit.element6.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 65
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(3) %s.sroa.6.0.arrayinit.element6.sroa_idx, ptr noundef nonnull align 1 dereferenceable(3) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 1), i64 3, i1 false), !tbaa.struct !10
  %s.sroa.7.0.arrayinit.element6.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 68
  store i32 42, ptr %s.sroa.7.0.arrayinit.element6.sroa_idx, align 4, !tbaa !11
  %s.sroa.8.0.arrayinit.element6.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 72
  store i8 98, ptr %s.sroa.8.0.arrayinit.element6.sroa_idx, align 8, !tbaa !9
  %s.sroa.9.0.arrayinit.element6.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 73
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(15) %s.sroa.9.0.arrayinit.element6.sroa_idx, ptr noundef nonnull align 1 dereferenceable(15) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 9), i64 15, i1 false), !tbaa.struct !16
  %s.sroa.10.0.arrayinit.element6.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 88
  store i16 -3, ptr %s.sroa.10.0.arrayinit.element6.sroa_idx, align 8, !tbaa !14
  %s.sroa.11.0.arrayinit.element6.sroa_idx = getelementptr inbounds nuw i8, ptr %arr, i64 90
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 2 dereferenceable(6) %s.sroa.11.0.arrayinit.element6.sroa_idx, ptr noundef nonnull align 2 dereferenceable(6) getelementptr inbounds nuw (i8, ptr @__const.main.s, i64 26), i64 6, i1 false), !tbaa.struct !17
  store i32 7, ptr %t.sroa.521.0.arrayinit.element.sroa_idx, align 4, !tbaa !18
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body
  %and = and i32 %add15, 127
  call void @llvm.lifetime.end.p0(ptr nonnull %arr) #3
  ret i32 %and

for.body:                                         ; preds = %entry, %for.body
  %indvars.iv = phi i64 [ 0, %entry ], [ %indvars.iv.next, %for.body ]
  %sum.034 = phi i32 [ 0, %entry ], [ %add15, %for.body ]
  %arrayidx9 = getelementptr inbounds nuw [32 x i8], ptr %arr, i64 %indvars.iv
  %i10 = getelementptr inbounds nuw i8, ptr %arrayidx9, i64 4
  %0 = load i32, ptr %i10, align 4, !tbaa !18
  %x = getelementptr inbounds nuw i8, ptr %arrayidx9, i64 16
  %1 = load double, ptr %x, align 16, !tbaa !20
  %conv13 = fptosi double %1 to i32
  %add14 = add i32 %0, %sum.034
  %add15 = add i32 %add14, %conv13
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, 3
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !21
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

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
!9 = !{!7, !7, i64 0}
!10 = !{i64 3, i64 4, !11, i64 7, i64 1, !9, i64 15, i64 8, !12, i64 23, i64 2, !14}
!11 = !{!6, !6, i64 0}
!12 = !{!13, !13, i64 0}
!13 = !{!"double", !7, i64 0}
!14 = !{!15, !15, i64 0}
!15 = !{!"short", !7, i64 0}
!16 = !{i64 7, i64 8, !12, i64 15, i64 2, !14}
!17 = !{}
!18 = !{!19, !6, i64 4}
!19 = !{!"S", !7, i64 0, !6, i64 4, !7, i64 8, !13, i64 16, !15, i64 24}
!20 = !{!19, !13, i64 16}
!21 = distinct !{!21, !22, !23}
!22 = !{!"llvm.loop.mustprogress"}
!23 = !{!"llvm.loop.unroll.disable"}
