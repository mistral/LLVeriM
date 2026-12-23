; ModuleID = 'c90-int-provenance.ll'
source_filename = "c90-int-provenance.ll"

@A = global [4 x i32] zeroinitializer
@B = global i32 0
@d = local_unnamed_addr global i64 20
@sink = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #0 {
  store i64 ptrtoint (ptr @B to i64), ptr @sink, align 8
  store i32 1, ptr @B, align 4
  %d = load i64, ptr @d, align 8
  %qi = add i64 %d, ptrtoint (ptr @A to i64)
  %q = inttoptr i64 %qi to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr @B, align 4
  ret i32 %v
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none) }
