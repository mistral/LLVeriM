; A disjoint-scope domain (the pin's format: !{name, i1 true, desc}, LangRef c46feed:7729-7737,
; 7797-7821): a store in scope S1 and a load in scope S2 of that domain on the same bytes. UB once
; scoped metadata is judged; unsupported in the first stage of --exact. LLVM 23.1.3's
; ScopedNoAliasAA has no disjoint domains (its domain is !{name, desc}): the tools at the version
; the gate pins do not exploit it, and LLVM 23.1.3's verifier rejects this module ("domain must
; have one or two operands").
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.experimental.noalias.scope.decl(metadata)

define i32 @main() {
entry:
  %p = alloca i32, align 4
  call void @llvm.experimental.noalias.scope.decl(metadata !23)
  call void @llvm.experimental.noalias.scope.decl(metadata !24)
  store i32 1, ptr %p, align 4, !alias.scope !23
  %v = load i32, ptr %p, align 4, !alias.scope !24
  ret i32 %v
}

!20 = distinct !{!20, i1 true, !"disjoint domain"}
!21 = distinct !{!21, !20}
!22 = distinct !{!22, !20}
!23 = !{!21}
!24 = !{!22}
