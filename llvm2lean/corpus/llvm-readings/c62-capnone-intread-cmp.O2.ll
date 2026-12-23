; ModuleID = 'c62-capnone-intread-cmp.ll'
source_filename = "c62-capnone-intread-cmp.ll"

@g = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @leak(ptr captures(none) %p) local_unnamed_addr #0 {
  %1 = ptrtoint ptr %p to i64
  store i64 %1, ptr @g, align 8
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef range(i32 0, 2) i32 @main() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  call void @leak(ptr nonnull %a)
  ret i32 0
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
