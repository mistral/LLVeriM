; ModuleID = 'c88-label-bits.ll'
source_filename = "c88-label-bits.ll"

@g = local_unnamed_addr global i32 0
@sink = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define range(i32 10, 18) i32 @main() local_unnamed_addr #0 {
entry:
  store i64 ptrtoint (ptr blockaddress(@main, %bb) to i64), ptr @sink, align 8
  br label %bb

bb:                                               ; preds = %entry
  %r = and i32 ptrtoint (ptr blockaddress(@main, %bb) to i32), 7
  %r10 = add nuw nsw i32 %r, 10
  ret i32 %r10
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
