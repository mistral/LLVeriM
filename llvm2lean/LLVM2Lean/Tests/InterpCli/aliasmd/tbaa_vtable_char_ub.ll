; C++'s "vtable pointer" type sits under the root beside "omnipotent char" (as in
; corpus/stage2/ll/cxx_classes.O1.ll), so char does not alias it: a char load of the bytes of a
; vtable-pointer store is UB (byte-wise hashing of a polymorphic object).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@vt = internal constant [2 x ptr] zeroinitializer, align 8

define i32 @main() {
entry:
  %obj = alloca ptr, align 8
  store ptr @vt, ptr %obj, align 8, !tbaa !5
  %c = load i8, ptr %obj, align 8, !tbaa !6
  ret i32 0
}

!1 = !{!"Simple C++ TBAA"}
!2 = !{!"omnipotent char", !1, i64 0}
!3 = !{!"vtable pointer", !1, i64 0}
!5 = !{!3, !3, i64 0}
!6 = !{!2, !2, i64 0}
