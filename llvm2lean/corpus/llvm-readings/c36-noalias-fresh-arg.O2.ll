; ModuleID = 'c36-noalias-fresh-arg.ll'
source_filename = "c36-noalias-fresh-arg.ll"

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nofree noinline nounwind willreturn memory(argmem: write, inaccessiblemem: readwrite, errnomem: write)
define noalias noundef ptr @f(ptr nofree writeonly captures(none) initializes((0, 8)) %out) local_unnamed_addr #1 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  store ptr %m, ptr %out, align 8
  ret ptr %m
}

; Function Attrs: mustprogress nofree nounwind willreturn memory(write, inaccessiblemem: readwrite, target_mem: none)
define noundef i32 @main() local_unnamed_addr #2 {
  %slot = alloca ptr, align 8
  %p = call ptr @f(ptr nonnull %slot)
  %q = load ptr, ptr %slot, align 8
  store i32 1, ptr %q, align 4
  ret i32 1
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nofree noinline nounwind willreturn memory(argmem: write, inaccessiblemem: readwrite, errnomem: write) }
attributes #2 = { mustprogress nofree nounwind willreturn memory(write, inaccessiblemem: readwrite, target_mem: none) }
