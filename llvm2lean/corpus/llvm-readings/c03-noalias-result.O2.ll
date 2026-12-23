; ModuleID = 'c03-noalias-result.ll'
source_filename = "c03-noalias-result.ll"

@g = global i32 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define noalias noundef nonnull ptr @f() local_unnamed_addr #0 {
  ret ptr @g
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #1 {
  store i32 2, ptr @g, align 4
  ret i32 2
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
