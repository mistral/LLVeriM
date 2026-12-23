; ModuleID = 'c01-tail-hide.ll'
source_filename = "c01-tail-hide.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read)
define i32 @g(ptr nofree readonly captures(none) %p) local_unnamed_addr #0 {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define i32 @main() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %r = tail call i32 @g(ptr nonnull %a)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
