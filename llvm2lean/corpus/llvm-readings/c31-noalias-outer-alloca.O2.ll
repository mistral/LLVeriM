; ModuleID = 'c31-noalias-outer-alloca.ll'
source_filename = "c31-noalias-outer-alloca.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define noalias ptr @f() local_unnamed_addr #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write)
define noundef i32 @mid(ptr nofree writeonly captures(none) initializes((0, 4)) %x) local_unnamed_addr #1 {
  store i32 1, ptr %x, align 4
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  %v = call i32 @mid(ptr nonnull %a)
  ret i32 %v
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
