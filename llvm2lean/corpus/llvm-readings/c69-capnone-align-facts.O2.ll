; ModuleID = 'c69-capnone-align-facts.ll'
source_filename = "c69-capnone-align-facts.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(inaccessiblemem: write)
define noundef range(i64 0, 16) i64 @low(ptr nofree readnone captures(none) %p) local_unnamed_addr #0 {
  ret i64 0
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define noundef range(i64 0, 16) i64 @lowp(ptr nofree readnone align 16 captures(none) %p) local_unnamed_addr #1 {
  ret i64 0
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(inaccessiblemem: write)
define noundef i32 @nz(ptr nofree readnone captures(none) %p) local_unnamed_addr #0 {
  ret i32 0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(inaccessiblemem: write)
define range(i32 40, 71) i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 16
  %l = call i64 @low(ptr nonnull %a)
  %lp = tail call i64 @lowp(ptr nonnull poison)
  %n = call i32 @nz(ptr nonnull %a)
  %l32 = trunc nuw nsw i64 %l to i32
  %lp32 = trunc nuw nsw i64 %lp to i32
  %s = add nuw nsw i32 %l32, 40
  %r = add nuw nsw i32 %s, %lp32
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(inaccessiblemem: write) }
