; The strip contract (`LLVM2Lean/Frontend/Strip.lean`): every kind `strip` removes, valid for
; llvm-as 23.1.3. Tests: `LLVM2Lean/Tests/Frontend/Strip.lean`, `LLVM2Lean/Tests/InterpCli/Proof.lean`,
; `sh LLVM2Lean/Tests/InterpCli/emit.sh LLVM2Lean/Tests/Frontend/strip/*.ll`. `main` returns 1.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.S = type { i32, i64 }

@g = global %struct.S zeroinitializer, align 8
@h = global %struct.S zeroinitializer, align 8

define i32 @main() {
entry:
  call void @llvm.experimental.noalias.scope.decl(metadata !10)
  store i32 1, ptr @g, align 8, !tbaa !5, !alias.scope !10, !noalias !13
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 @h, ptr align 8 @g, i64 16, i1 false), !tbaa.struct !16
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  %v = load i32, ptr @h, align 8, !tbaa !5, !llvm.access.group !17, !range !20
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 4
  br i1 %c, label %loop, label %exit, !llvm.loop !18

exit:
  ret i32 %v
}

declare void @llvm.experimental.noalias.scope.decl(metadata)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)

!llvm.errno.tbaa = !{!5}

!5 = !{!6, !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!10 = !{!11}
!11 = distinct !{!11, !12, !"main: %p"}
!12 = distinct !{!12, !"main"}
!13 = !{!14}
!14 = distinct !{!14, !12, !"main: %q"}
!16 = !{i64 0, i64 4, !5, i64 8, i64 8, !21}
!17 = distinct !{}
!18 = distinct !{!18, !19, !23, !{!"llvm.loop.parallel_accesses", !17}}
!19 = !{!"llvm.loop.unroll.disable"}
!20 = !{i32 0, i32 10}
!21 = !{!22, !22, i64 0}
!22 = !{!"long", !7, i64 0}
!23 = !{!"llvm.loop.parallel_accesses", !17}
