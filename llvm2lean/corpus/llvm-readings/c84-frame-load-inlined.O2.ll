; ModuleID = 'c84-frame-load-inlined.ll'
source_filename = "c84-frame-load-inlined.ll"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef range(i32 1, 3) i32 @main() local_unnamed_addr #0 {
  ret i32 2
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
