; LangRef's scoped example made concrete: a store in scope S and a load whose !noalias lists S
; touch the same bytes, both after the scope's declaration. UB once scoped metadata is judged
; (subset test, LangRef c46feed:7720-7727). The first stage of --exact judges no scoped pair: the
; module has both carriers, so the first execution of a carrier answers unsupported. The domain is
; in LLVM 23.1.3's format !{self, desc} (as Clang 23.1.3 emits it), which the pin's verifier
; rejects (it wants !{name, i1 disjoint, desc}): how the front end reads that format is open.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.experimental.noalias.scope.decl(metadata)

define i32 @main() {
entry:
  %p = alloca i32, align 4
  call void @llvm.experimental.noalias.scope.decl(metadata !22)
  store i32 1, ptr %p, align 4, !alias.scope !22
  %v = load i32, ptr %p, align 4, !noalias !22
  ret i32 %v
}

!20 = distinct !{!20, !"domain"}
!21 = distinct !{!21, !20, !"scope"}
!22 = !{!21}
