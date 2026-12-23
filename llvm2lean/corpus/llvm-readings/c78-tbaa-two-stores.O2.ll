; ModuleID = 'c78-tbaa-two-stores.ll'
source_filename = "c78-tbaa-two-stores.ll"

@n = local_unnamed_addr global i32 2

; Function Attrs: nofree noinline norecurse nosync nounwind memory(read, argmem: write, inaccessiblemem: none, target_mem: none)
define void @f(ptr nofree writeonly captures(none) initializes((0, 4)) %p, ptr nofree writeonly captures(none) initializes((0, 2)) %q) local_unnamed_addr #0 {
latch.peel:
  store i32 1, ptr %p, align 4, !tbaa !0
  store i16 9, ptr %q, align 2, !tbaa !4
  ret void
}

; Function Attrs: nofree norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none)
define range(i32 0, 256) i32 @main() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  call void @f(ptr nonnull %a, ptr nonnull %a)
  %b = load i8, ptr %a, align 4, !tbaa !6
  %r = zext i8 %b to i32
  ret i32 %r
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(read, argmem: write, inaccessiblemem: none, target_mem: none) }
attributes #1 = { nofree norecurse nosync nounwind memory(read, inaccessiblemem: none, target_mem: none) }

!0 = !{!1, !1, i64 0}
!1 = !{!"int", !2, i64 0}
!2 = !{!"omnipotent char", !3, i64 0}
!3 = !{!"Simple C/C++ TBAA"}
!4 = !{!5, !5, i64 0}
!5 = !{!"short", !2, i64 0}
!6 = !{!2, !2, i64 0}
