; ModuleID = 'c83-frame-load.ll'
source_filename = "c83-frame-load.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define noalias noundef nonnull ptr @leak() #0 {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  ret ptr %a
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() #1 {
  %p = call ptr @leak()
  %v = load i32, ptr %p, align 4
  %f = freeze i32 %v
  %z = and i32 %f, 0
  %r = add i32 %z, 3
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
