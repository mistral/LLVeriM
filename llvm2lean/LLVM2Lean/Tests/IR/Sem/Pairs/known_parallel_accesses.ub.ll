; Known gap (row "alias metadata and access groups are dropped"; docs: metadata, "Alias metadata"): every memory access of the loop is in access
; group !0, which the loop's llvm.loop.parallel_accesses lists, so the loop claims no loop-carried
; dependency; but a[i + 1] = a[i] + 1 carries one: "If there is a loop-carried dependency, the
; behavior is undefined" (LangRef c46feed:8716-8720). LLVM2Lean drops both kinds of metadata.
define i32 @main() {
entry:
  %a = alloca [4 x i32], align 4
  store i32 0, ptr %a, align 4
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %p = getelementptr inbounds i32, ptr %a, i64 %i
  %v = load i32, ptr %p, align 4, !llvm.access.group !0
  %w = add i32 %v, 1
  %i1 = add nuw nsw i64 %i, 1
  %q = getelementptr inbounds i32, ptr %a, i64 %i1
  store i32 %w, ptr %q, align 4, !llvm.access.group !0
  %c = icmp ult i64 %i1, 3
  br i1 %c, label %loop, label %exit, !llvm.loop !1
exit:
  %e = getelementptr inbounds i32, ptr %a, i64 3
  %r = load i32, ptr %e, align 4
  ret i32 %r
}
!0 = distinct !{}
!1 = distinct !{!1, !2}
!2 = !{!"llvm.loop.parallel_accesses", !0}
