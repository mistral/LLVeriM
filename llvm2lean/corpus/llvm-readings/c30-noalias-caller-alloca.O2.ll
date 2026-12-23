; ModuleID = 'c30-noalias-caller-alloca.ll'
source_filename = "c30-noalias-caller-alloca.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define noalias ptr @f() local_unnamed_addr #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  ret i32 1
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
