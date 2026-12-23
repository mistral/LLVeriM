; A loop whose latch lists its accesses' group in llvm.loop.parallel_accesses, with a loop-carried
; dependence: iteration i stores a[i+1], iteration i+1 loads it. UB once access groups are judged;
; the first stage of --exact does not judge them and answers unsupported at the first execution of
; a carrier of a listed group.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = alloca [4 x i32], align 16
  store i32 1, ptr %a, align 16
  br label %loop

loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %pi = getelementptr inbounds i32, ptr %a, i64 %i
  %v = load i32, ptr %pi, align 4, !llvm.access.group !20
  %w = add i32 %v, 1
  %i1 = add nuw nsw i64 %i, 1
  %pn = getelementptr inbounds i32, ptr %a, i64 %i1
  store i32 %w, ptr %pn, align 4, !llvm.access.group !20
  %d = icmp eq i64 %i1, 3
  br i1 %d, label %exit, label %loop, !llvm.loop !21

exit:
  %p3 = getelementptr inbounds i32, ptr %a, i64 3
  %r = load i32, ptr %p3, align 4
  ret i32 %r
}

!20 = distinct !{}
!21 = distinct !{!21, !22}
!22 = !{!"llvm.loop.parallel_accesses", !20}
