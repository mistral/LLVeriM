; ModuleID = 'c63-capnone-addr-malloc-cmp.ll'
source_filename = "c63-capnone-addr-malloc-cmp.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @leak(ptr nofree readnone captures(none) %p) local_unnamed_addr #1 {
  %i = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %i to ptr
  store ptr %q, ptr @gp, align 8
  ret void
}

; Function Attrs: mustprogress nofree nounwind willreturn memory(write, inaccessiblemem: readwrite, target_mem: none)
define noundef i32 @main() local_unnamed_addr #2 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  tail call void @leak(ptr %m)
  ret i32 0
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree nounwind willreturn memory(write, inaccessiblemem: readwrite, target_mem: none) }
