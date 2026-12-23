; ModuleID = 'c54-returned-mismatch.ll'
source_filename = "c54-returned-mismatch.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define i32 @id(i32 returned %x) local_unnamed_addr #0 {
  %y = add i32 %x, 1
  ret i32 %y
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #1 {
  ret i32 3
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
