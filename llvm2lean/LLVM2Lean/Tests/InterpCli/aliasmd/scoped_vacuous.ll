; !noalias carriers and no !alias.scope carrier in the module (the corpus's cxx_sret pattern): no
; scoped pair can form (LangRef c46feed:7712-7720), so the metadata changes nothing. Defined.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 4, ptr %p, align 4, !noalias !22
  %v = load i32, ptr %p, align 4, !noalias !22
  ret i32 %v
}

!20 = distinct !{!20, !"domain"}
!21 = distinct !{!21, !20, !"scope"}
!22 = !{!21}
