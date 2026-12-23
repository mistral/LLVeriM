; ModuleID = 'c70-zero-size-kinds.ll'
source_filename = "c70-zero-size-kinds.ll"

@g = local_unnamed_addr global i32 0
@cg = local_unnamed_addr constant i32 5
@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #1

; Function Attrs: mustprogress noinline nounwind willreturn memory(readwrite, argmem: none, target_mem: none)
define noalias noundef ptr @freed() local_unnamed_addr #2 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  tail call void @free(ptr %m)
  ret ptr %m
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define noalias noundef nonnull ptr @frame() local_unnamed_addr #3 {
  %a = alloca i32, align 4
  ret ptr %a
}

; Function Attrs: mustprogress nounwind willreturn memory(readwrite, target_mem: none)
define noundef i32 @freed_load() local_unnamed_addr #4 {
  %p = tail call ptr @freed()
  ret i32 3
}

; Function Attrs: mustprogress nounwind willreturn memory(readwrite, target_mem: none)
define noundef i32 @freed_store() local_unnamed_addr #4 {
  %p = tail call ptr @freed()
  ret i32 3
}

; Function Attrs: mustprogress nounwind willreturn memory(readwrite, target_mem: none)
define noundef i32 @freed_memcpy() local_unnamed_addr #4 {
  %p = tail call ptr @freed()
  ret i32 3
}

; Function Attrs: mustprogress nounwind willreturn memory(readwrite, target_mem: none)
define noundef i32 @freed_memset() local_unnamed_addr #4 {
  %p = tail call ptr @freed()
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @frame_load() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @frame_store() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @frame_memset() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @lt_load() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @lt_store() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @oob_load() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @oob_store() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @oob_memcpy() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @oob_memset() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @ro_store() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @ro_memset() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @ro_memcpy() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @peek() local_unnamed_addr #3 {
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @tail_load() local_unnamed_addr #6 {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  ret i32 3
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @nm() local_unnamed_addr #3 {
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @nomodref() local_unnamed_addr #5 {
  ret i32 3
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #5 {
  ret i32 0
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" }
attributes #2 = { mustprogress noinline nounwind willreturn memory(readwrite, argmem: none, target_mem: none) }
attributes #3 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #4 = { mustprogress nounwind willreturn memory(readwrite, target_mem: none) }
attributes #5 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
attributes #6 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
