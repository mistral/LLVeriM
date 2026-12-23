; ModuleID = 'c57-memnone-read.ll'
source_filename = "c57-memnone-read.ll"

@g = local_unnamed_addr global i32 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define i32 @rd() local_unnamed_addr #0 {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #1 {
  store i32 7, ptr @g, align 4
  ret i32 0
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
