; ModuleID = 'c50-zero-null-phi-store.ll'
source_filename = "c50-zero-null-phi-store.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(inaccessiblemem: write)
define noundef i32 @f(i1 %c, ptr nofree readnone captures(none) %q) local_unnamed_addr #0 {
entry:
  ret i32 0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(inaccessiblemem: write)
define noundef i32 @main() local_unnamed_addr #1 {
  %r = tail call i32 @f(i1 true, ptr nonnull poison)
  ret i32 0
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(inaccessiblemem: write) }
