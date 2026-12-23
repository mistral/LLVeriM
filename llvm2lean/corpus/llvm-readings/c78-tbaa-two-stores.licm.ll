; ModuleID = 'c78-tbaa-two-stores.ll'
source_filename = "c78-tbaa-two-stores.ll"

@n = global i32 2

; Function Attrs: noinline
define void @f(ptr %p, ptr %q) #0 {
entry:
  %n = load i32, ptr @n, align 4
  store i32 1, ptr %p, align 4, !tbaa !0
  br label %loop

loop:                                             ; preds = %latch, %entry
  %i = phi i32 [ 0, %entry ], [ %i1, %latch ]
  %first = icmp eq i32 %i, 0
  br i1 %first, label %wr, label %latch

wr:                                               ; preds = %loop
  store i16 9, ptr %q, align 2, !tbaa !4
  br label %latch

latch:                                            ; preds = %wr, %loop
  %i1 = add i32 %i, 1
  %c = icmp slt i32 %i1, %n
  br i1 %c, label %loop, label %exit

exit:                                             ; preds = %latch
  ret void
}

define i32 @main() {
  %a = alloca i32, align 4
  call void @f(ptr %a, ptr %a)
  %b = load i8, ptr %a, align 4, !tbaa !6
  %r = zext i8 %b to i32
  ret i32 %r
}

attributes #0 = { noinline }

!0 = !{!1, !1, i64 0}
!1 = !{!"int", !2, i64 0}
!2 = !{!"omnipotent char", !3, i64 0}
!3 = !{!"Simple C/C++ TBAA"}
!4 = !{!5, !5, i64 0}
!5 = !{!"short", !2, i64 0}
!6 = !{!2, !2, i64 0}
