; ModuleID = 'c11-tbaa-violated.ll'
source_filename = "c11-tbaa-violated.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write)
define noundef i32 @f(ptr nofree writeonly captures(none) initializes((0, 4)) %p, ptr nofree writeonly captures(none) initializes((0, 2)) %q) local_unnamed_addr #0 {
  store i32 1, ptr %p, align 4, !tbaa !0
  store i16 9, ptr %q, align 2, !tbaa !4
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %r = call i32 @f(ptr nonnull %a, ptr nonnull %a)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }

!0 = !{!1, !1, i64 0}
!1 = !{!"int", !2, i64 0}
!2 = !{!"omnipotent char", !3, i64 0}
!3 = !{!"Simple C/C++ TBAA"}
!4 = !{!5, !5, i64 0}
!5 = !{!"short", !2, i64 0}
