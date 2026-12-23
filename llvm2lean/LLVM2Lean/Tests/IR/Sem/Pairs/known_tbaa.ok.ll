; Control: every access carries the "int" tag.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4, !tbaa !3
  store i32 2, ptr %a, align 4, !tbaa !3
  %v = load i32, ptr %a, align 4, !tbaa !3
  ret i32 %v
}
!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!2, !2, i64 0}
