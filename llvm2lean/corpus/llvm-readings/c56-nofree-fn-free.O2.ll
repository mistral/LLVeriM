; ModuleID = 'c56-nofree-fn-free.ll'
source_filename = "c56-nofree-fn-free.ll"

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #1

; Function Attrs: mustprogress nofree noinline nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @killer(ptr captures(none) %p) local_unnamed_addr #2 {
  tail call void @free(ptr %p)
  ret void
}

; Function Attrs: mustprogress nofree noinline nosync nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite)
define i32 @use(ptr nofree align 4 captures(none) dereferenceable(4) %p, i1 %c) local_unnamed_addr #3 {
entry:
  tail call void @killer(ptr nonnull %p)
  %v = load i32, ptr %p, align 4
  %spec.select = select i1 %c, i32 %v, i32 0
  ret i32 %spec.select
}

; Function Attrs: mustprogress nofree nounwind willreturn memory(readwrite, argmem: none, target_mem: none)
define i32 @main() local_unnamed_addr #4 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  store i32 5, ptr %m, align 4
  %r = tail call i32 @use(ptr nonnull %m, i1 false)
  ret i32 %r
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" }
attributes #2 = { mustprogress nofree noinline nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite) }
attributes #3 = { mustprogress nofree noinline nosync nounwind willreturn memory(argmem: readwrite, inaccessiblemem: readwrite) }
attributes #4 = { mustprogress nofree nounwind willreturn memory(readwrite, argmem: none, target_mem: none) }
