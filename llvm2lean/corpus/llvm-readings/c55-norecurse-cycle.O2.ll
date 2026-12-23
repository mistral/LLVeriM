; ModuleID = 'c55-norecurse-cycle.ll'
source_filename = "c55-norecurse-cycle.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define i32 @rec(i32 returned %n) local_unnamed_addr #0 {
entry:
  ret i32 %n
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #1 {
  ret i32 2
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
