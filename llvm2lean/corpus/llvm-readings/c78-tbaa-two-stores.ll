; Two stores whose TBAA tags do not alias (`int`, `short`) meet on a byte; a later `char` load
; reads it. The loop stores the `int` on each of its two iterations and the `short` on the first:
; the last write is the `int`'s, exit 1. LICM hoists the `int` store out of the loop, the `short`
; store counting as no alias by TBAA (`c78-tbaa-two-stores.licm.ll`), so the `short` is written
; last: exit 9. No load reads a byte whose last write's tag does not alias its own.
; CLANG: yes
; LangRef c46feed:7594-7600: "If memory accesses alias even though they are noalias according to
; `!tbaa` metadata, the behavior is undefined". Ours: `unsupported` (a pair other than a
; read and the store it reads, `AATier`); the reading this case supports: UB.
; PASSES: licm
@n = global i32 2
define void @f(ptr %p, ptr %q) noinline {
entry:
  %n = load i32, ptr @n
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %latch ]
  store i32 1, ptr %p, align 4, !tbaa !4
  %first = icmp eq i32 %i, 0
  br i1 %first, label %wr, label %latch
wr:
  store i16 9, ptr %q, align 2, !tbaa !5
  br label %latch
latch:
  %i1 = add i32 %i, 1
  %c = icmp slt i32 %i1, %n
  br i1 %c, label %loop, label %exit
exit:
  ret void
}
define i32 @main() {
  %a = alloca i32, align 4
  call void @f(ptr %a, ptr %a)
  %b = load i8, ptr %a, align 4, !tbaa !6
  %r = zext i8 %b to i32
  ret i32 %r
}
!0 = !{!"Simple C/C++ TBAA"}
!1 = !{!"omnipotent char", !0, i64 0}
!2 = !{!"int", !1, i64 0}
!3 = !{!"short", !1, i64 0}
!4 = !{!2, !2, i64 0}
!5 = !{!3, !3, i64 0}
!6 = !{!1, !1, i64 0}
