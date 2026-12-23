; Known gap (row "alias metadata and access groups are dropped"; docs: metadata, "Alias metadata"):
; the two stores access the same bytes with the scalar types "int" and "long", which do not alias
; under !tbaa: "If memory accesses alias even though they are noalias according to !tbaa metadata,
; the behavior is undefined" (LangRef 23.1.3:7399-7401). LLVM2Lean runs the module with its alias
; metadata stripped.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4, !tbaa !3
  store i32 2, ptr %a, align 4, !tbaa !5
  %v = load i32, ptr %a, align 4, !tbaa !3
  ret i32 %v
}
!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!2, !2, i64 0}
!4 = !{!"long", !1, i64 0}
!5 = !{!4, !4, i64 0}
