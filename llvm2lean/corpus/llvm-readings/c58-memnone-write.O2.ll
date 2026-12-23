; ModuleID = 'c58-memnone-write.ll'
source_filename = "c58-memnone-write.ll"

@g = local_unnamed_addr global i32 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @wr() local_unnamed_addr #0 {
  store i32 7, ptr @g, align 4
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #1 {
  store i32 5, ptr @g, align 4
  ret i32 5
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
