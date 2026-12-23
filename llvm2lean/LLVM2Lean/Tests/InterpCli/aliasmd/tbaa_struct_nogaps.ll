; A struct copy {int a; int b;} whose !tbaa.struct fields tile the 8 bytes: no gap. The first stage
; of --exact answers a pending unsupported at the copy; defined once !tbaa.struct is judged.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)

define i32 @main() {
entry:
  %src = alloca { i32, i32 }, align 4
  %dst = alloca { i32, i32 }, align 4
  store i32 1, ptr %src, align 4, !tbaa !31
  %sb = getelementptr inbounds i8, ptr %src, i64 4
  store i32 2, ptr %sb, align 4, !tbaa !32
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr align 4 %src, i64 8, i1 false), !tbaa.struct !33
  %db = getelementptr inbounds i8, ptr %dst, i64 4
  %v = load i32, ptr %db, align 4, !tbaa !32
  ret i32 %v
}

!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!"float", !1, i64 0}
!4 = !{!"short", !1, i64 0}
!10 = !{!2, !2, i64 0}
!11 = !{!3, !3, i64 0}
!12 = !{!1, !1, i64 0}
!13 = !{!4, !4, i64 0}
!30 = !{!"P", !2, i64 0, !2, i64 4}
!31 = !{!30, !2, i64 0}
!32 = !{!30, !2, i64 4}
!33 = !{i64 0, i64 4, !10, i64 4, i64 4, !10}
