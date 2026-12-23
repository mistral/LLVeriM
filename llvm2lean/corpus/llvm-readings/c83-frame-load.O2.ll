; ModuleID = 'c83-frame-load.ll'
source_filename = "c83-frame-load.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define noalias noundef nonnull ptr @leak() local_unnamed_addr #0 {
  %a = alloca i32, align 4
  ret ptr %a
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #1 {
  ret i32 3
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
