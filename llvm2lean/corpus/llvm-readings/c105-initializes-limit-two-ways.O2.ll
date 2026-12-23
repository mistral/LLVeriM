; ModuleID = 'c105-initializes-limit-two-ways.ll'
source_filename = "c105-initializes-limit-two-ways.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @fa(ptr nofree readnone captures(none) initializes((0, 4)) %p) local_unnamed_addr #0 {
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @fr(ptr readonly captures(none) initializes((0, 4)) %p) local_unnamed_addr #0 {
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @fi(ptr nofree readnone captures(none) initializes((0, 4)) %p) local_unnamed_addr #0 {
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write)
define void @g(ptr nofree writeonly captures(none) initializes((4, 8)) %p) local_unnamed_addr #1 {
  %q = getelementptr i8, ptr %p, i64 4
  store i32 1, ptr %q, align 4
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @dse_argread() local_unnamed_addr #2 {
  ret i32 7
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @dse_readonly() local_unnamed_addr #2 {
  ret i32 7
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define i32 @fa_init() local_unnamed_addr #2 {
  %a = alloca [2 x i32], align 4
  store i32 7, ptr %a, align 4
  call void @g(ptr nonnull %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #2 {
  ret i32 0
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
