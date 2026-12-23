; Known gap (row "alias metadata and access groups are dropped"; docs: metadata, "Alias metadata"):
; the second store is declared not to alias the accesses of scope !2 (!noalias), and it accesses the
; same bytes: "If accesses from different collections alias, the behavior is undefined" (LangRef
; c46feed:7712-7720). LLVM2Lean runs the module with its alias metadata stripped.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4, !alias.scope !2
  store i32 2, ptr %a, align 4, !noalias !2
  %v = load i32, ptr %a, align 4, !alias.scope !2
  ret i32 %v
}
!0 = distinct !{!0, !"domain"}
!1 = distinct !{!1, !0, !"scope"}
!2 = !{!1}
