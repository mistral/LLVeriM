; The copy of tbaa_struct_gaps.ll, then a byte load of a padding byte of the destination: its value
; is unspecified after the copy. Unsupported (terminal), in the first stage of --exact and once
; !tbaa.struct is judged.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)

define i32 @main() {
entry:
  %src = alloca { i8, i32 }, align 4
  %dst = alloca { i8, i32 }, align 4
  call void @llvm.memset.p0.i64(ptr align 4 %src, i8 0, i64 8, i1 false)
  store i8 1, ptr %src, align 4, !tbaa !31
  %si = getelementptr inbounds i8, ptr %src, i64 4
  store i32 2, ptr %si, align 4, !tbaa !32
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr align 4 %src, i64 8, i1 false), !tbaa.struct !33
  %dp = getelementptr inbounds i8, ptr %dst, i64 1
  %c = load i8, ptr %dp, align 1
  %v = zext i8 %c to i32
  ret i32 %v
}

declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg)

!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!"float", !1, i64 0}
!4 = !{!"short", !1, i64 0}
!10 = !{!2, !2, i64 0}
!11 = !{!3, !3, i64 0}
!12 = !{!1, !1, i64 0}
!13 = !{!4, !4, i64 0}
!30 = !{!"S", !1, i64 0, !2, i64 4}
!31 = !{!30, !1, i64 0}
!32 = !{!30, !2, i64 4}
!33 = !{i64 0, i64 1, !12, i64 4, i64 4, !10}
