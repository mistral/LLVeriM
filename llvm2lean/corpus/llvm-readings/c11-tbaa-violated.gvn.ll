; ModuleID = 'c11-tbaa-violated.ll'
source_filename = "c11-tbaa-violated.ll"

; Function Attrs: noinline
define i32 @f(ptr %p, ptr %q) #0 {
  store i32 1, ptr %p, align 4, !tbaa !0
  store i16 9, ptr %q, align 2, !tbaa !4
  ret i32 1
}

define i32 @main() {
  %a = alloca i32, align 4
  %r = call i32 @f(ptr %a, ptr %a)
  ret i32 %r
}

attributes #0 = { noinline }

!0 = !{!1, !1, i64 0}
!1 = !{!"int", !2, i64 0}
!2 = !{!"omnipotent char", !3, i64 0}
!3 = !{!"Simple C/C++ TBAA"}
!4 = !{!5, !5, i64 0}
!5 = !{!"short", !2, i64 0}
