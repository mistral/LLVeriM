; Control: every access is in scope !2, none is declared not to alias it.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4, !alias.scope !2
  store i32 2, ptr %a, align 4, !alias.scope !2
  %v = load i32, ptr %a, align 4, !alias.scope !2
  ret i32 %v
}
!0 = distinct !{!0, !"domain"}
!1 = distinct !{!1, !0, !"scope"}
!2 = !{!1}
