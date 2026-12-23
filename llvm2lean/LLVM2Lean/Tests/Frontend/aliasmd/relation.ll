; The relation of access tags (`LLVM2Lean/Frontend/Elab/AliasMd.lean`, `LLVM2Lean/Tests/Frontend/AliasMd.lean`),
; valid for llvm-as 23.1.3: one store per tag, in the order of the tags. The tree is LangRef's
; example (c46feed:7604-7640) with Clang's "vtable pointer" beside "omnipotent char"
; (corpus/stage2/ll/cxx_classes.O1.ll), plus: a second numbering of `int` (one node once uniqued),
; two fields at one offset (a zero-size bit-field), a struct whose fields at one offset lead to a
; defined and an undefined walk, a second root, a tag in the scalar format and one in the new
; format, Clang's struct of one field (`{name, field, 0}`, also a scalar's shape), a two-operand
; scalar base that is not its access type, and two fields at one offset that both lead to the
; access type.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @f(ptr %p) {
  store i32 0, ptr %p, align 4, !tbaa !10
  store i32 0, ptr %p, align 4, !tbaa !11
  store i32 0, ptr %p, align 4, !tbaa !12
  store i32 0, ptr %p, align 4, !tbaa !13
  store i32 0, ptr %p, align 4, !tbaa !14
  store i32 0, ptr %p, align 4, !tbaa !15
  store i32 0, ptr %p, align 4, !tbaa !16
  store i32 0, ptr %p, align 4, !tbaa !17
  store i32 0, ptr %p, align 4, !tbaa !18
  store i32 0, ptr %p, align 4, !tbaa !31
  store i32 0, ptr %p, align 4, !tbaa !42
  store i32 0, ptr %p, align 4, !tbaa !51
  store i32 0, ptr %p, align 4, !tbaa !60
  store i32 0, ptr %p, align 4, !tbaa !20
  store i32 0, ptr %p, align 4, !tbaa !21
  store i32 0, ptr %p, align 4, !tbaa !22
  store i32 0, ptr %p, align 4, !tbaa !71
  store i32 0, ptr %p, align 4, !tbaa !73
  store i32 0, ptr %p, align 4, !tbaa !82
  ret void
}

!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!"float", !1, i64 0}
!4 = !{!"vtable pointer", !0, i64 0}
!5 = !{!"int", !1, i64 0}
!6 = !{!"Inner", !2, i64 0, !3, i64 4}
!7 = !{!"Outer", !3, i64 0, !8, i64 4, !6, i64 12}
!8 = !{!"double", !1, i64 0}
!10 = !{!2, !2, i64 0}
!11 = !{!3, !3, i64 0}
!12 = !{!1, !1, i64 0}
!13 = !{!4, !4, i64 0}
!14 = !{!5, !5, i64 0}
!15 = !{!7, !3, i64 0}
!16 = !{!7, !2, i64 12}
!17 = !{!7, !3, i64 16}
!18 = !{!6, !2, i64 0}
!20 = !{!"long", !1}
!21 = !{!20, !20, i64 0}
!22 = !{!"short", !1, i64 1}
!30 = !{!"Bits", !2, i64 0, !3, i64 0, !2, i64 4}
!31 = !{!30, !3, i64 0}
!40 = !{!"Other root"}
!41 = !{!"x", !40, i64 0}
!42 = !{!41, !41, i64 0}
!50 = !{!"P", !2, i64 0, !6, i64 0}
!51 = !{!50, !3, i64 4}
!60 = !{!61, !61, i64 0, i64 4}
!61 = !{!1, i64 4, !"int"}
!70 = !{!"_ZTS3Err", !2, i64 0}
!71 = !{!70, !2, i64 0}
!72 = !{!"y", !1}
!73 = !{!72, !1, i64 0}
!80 = !{!"Two", !6, i64 0, !81, i64 0}
!81 = !{!"InnerB", !2, i64 0}
!82 = !{!80, !2, i64 0}
