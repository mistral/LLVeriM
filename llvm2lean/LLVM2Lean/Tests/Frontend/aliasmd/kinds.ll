; What each statement records (`LLVM2Lean/Frontend/Elab/AliasMd.lean`, `LLVM2Lean/Tests/Frontend/AliasMd.lean`),
; valid for llvm-as 23.1.3. IR positions: the phi is a parameter and the `llvm.assume` bundle adds
; two calls, so the tagged store of `loop` is its instruction 3. Tags on a call other than a copy, and
; on `atomicrmw`, are pending; a `!tbaa.struct` copy has gaps unless its triples cover its constant
; length, and a store with it has none; a group counts when `llvm.loop.parallel_accesses` lists it; the scoped kinds count since
; the module carries both; an attachment on an `add` makes no access.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @ext(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)
declare void @llvm.assume(i1)

define i32 @g(ptr %p, ptr %q, i64 %n) {
entry:
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i64 4) ]
  store i32 %i, ptr %p, align 4, !tbaa !10
  %v = load i32, ptr %q, align 4, !tbaa !11, !llvm.access.group !30
  %w = load i32, ptr %q, align 4, !llvm.access.group !31
  %s = add i32 %v, %w, !noalias !40
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 4
  br i1 %c, label %loop, label %exit, !llvm.loop !20

exit:
  call void @ext(ptr %p), !tbaa !10
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %p, ptr align 4 %q, i64 8, i1 false), !tbaa !10
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %p, ptr align 4 %q, i64 8, i1 false), !tbaa.struct !50
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %p, ptr align 4 %q, i64 12, i1 false), !tbaa.struct !50
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %p, ptr align 4 %q, i64 %n, i1 false), !tbaa.struct !50
  %o = atomicrmw add ptr %p, i32 1 seq_cst, !tbaa !10
  store i32 %s, ptr %q, align 4, !alias.scope !41
  store i32 %s, ptr %p, align 4, !tbaa.struct !50
  ret i32 %v
}

!llvm.errno.tbaa = !{!10}

!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!10 = !{!2, !2, i64 0}
!11 = !{!1, !1, i64 0}
!20 = distinct !{!20, !21}
!21 = !{!"llvm.loop.parallel_accesses", !30}
!30 = distinct !{}
!31 = distinct !{}
!40 = !{!42}
!41 = !{!42}
!42 = distinct !{!42, !43, !"g: s"}
!43 = distinct !{!43, !"g"}
!50 = !{i64 0, i64 4, !10, i64 4, i64 4, !10}
