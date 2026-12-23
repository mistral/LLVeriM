; ModuleID = 'c35-noalias-fresh-global.ll'
source_filename = "c35-noalias-fresh-global.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nofree noinline nounwind willreturn memory(write, argmem: none, inaccessiblemem: readwrite, target_mem: none)
define noalias noundef ptr @f() local_unnamed_addr #1 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  store ptr %m, ptr @gp, align 8
  ret ptr %m
}

; Function Attrs: mustprogress nofree nounwind willreturn memory(readwrite, argmem: write, target_mem: none)
define noundef i32 @main() local_unnamed_addr #2 {
  %p = tail call ptr @f()
  %q = load ptr, ptr @gp, align 8
  store i32 1, ptr %q, align 4
  ret i32 1
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nofree noinline nounwind willreturn memory(write, argmem: none, inaccessiblemem: readwrite, target_mem: none) }
attributes #2 = { mustprogress nofree nounwind willreturn memory(readwrite, argmem: write, target_mem: none) }
