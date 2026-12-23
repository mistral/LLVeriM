; ModuleID = 'c48-noalias-outer-byval.ll'
source_filename = "c48-noalias-outer-byval.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define noalias ptr @h() local_unnamed_addr #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @mid(ptr %q) local_unnamed_addr #1 {
  store ptr %q, ptr @gp, align 8
  store i32 1, ptr %q, align 4
  ret i32 1
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @f(ptr byval(i32) align 4 %x) local_unnamed_addr #1 {
  %r = call i32 @mid(ptr nonnull %x)
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  %r = tail call i32 @f(ptr nonnull byval(i32) align 4 %a)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
