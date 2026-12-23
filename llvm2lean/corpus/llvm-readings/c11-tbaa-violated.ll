; Accesses whose TBAA tags do not alias meet on a byte; LangRef makes aliasing such accesses UB.
; Ours: UB (the load reads bytes whose last write is a store whose tag is noalias with the
; load's); the two stores alone would be `unsupported`.
; PASSES: gvn
define i32 @f(ptr %p, ptr %q) noinline {
  store i32 1, ptr %p, align 4, !tbaa !5
  store i16 9, ptr %q, align 2, !tbaa !8
  %v = load i32, ptr %p, align 4, !tbaa !5
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  %r = call i32 @f(ptr %a, ptr %a)
  ret i32 %r
}
!3 = !{!"omnipotent char", !4, i64 0}
!4 = !{!"Simple C/C++ TBAA"}
!5 = !{!6, !6, i64 0}
!6 = !{!"int", !3, i64 0}
!7 = !{!"short", !3, i64 0}
!8 = !{!7, !7, i64 0}
