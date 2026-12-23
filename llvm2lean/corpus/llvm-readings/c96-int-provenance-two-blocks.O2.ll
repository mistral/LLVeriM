; ModuleID = 'c96-int-provenance-two-blocks.ll'
source_filename = "c96-int-provenance-two-blocks.ll"

@A = global i32 5
@B = global i32 7
@sink = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none)
define i32 @a_first() local_unnamed_addr #0 {
  store i64 ptrtoint (ptr @B to i64), ptr @sink, align 8
  %x = load i32, ptr @A, align 4
  %y = load i32, ptr getelementptr (i8, ptr @A, i64 sub (i64 ptrtoint (ptr @B to i64), i64 ptrtoint (ptr @A to i64))), align 4
  %r = add i32 %y, %x
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none)
define i32 @b_first() local_unnamed_addr #0 {
  store i64 ptrtoint (ptr @B to i64), ptr @sink, align 8
  %y = load i32, ptr getelementptr (i8, ptr @A, i64 sub (i64 ptrtoint (ptr @B to i64), i64 ptrtoint (ptr @A to i64))), align 4
  %x = load i32, ptr @A, align 4
  %r = add i32 %x, %y
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #1 {
  ret i32 0
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
