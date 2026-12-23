; ModuleID = 'c67-realloc-addr0.ll'
source_filename = "c67-realloc-addr0.ll"

; Function Attrs: mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) local_unnamed_addr #0

; Function Attrs: mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite)
declare void @free(ptr allocptr noundef captures(none)) local_unnamed_addr #1

; Function Attrs: mustprogress nounwind willreturn memory(readwrite, argmem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #2 {
  %m = tail call dereferenceable_or_null(4) ptr @malloc(i64 4)
  store i32 7, ptr %m, align 4
  %a = ptrtoint ptr %m to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %n
  tail call void @free(ptr %z)
  tail call void @free(ptr %m)
  ret i32 7
}

attributes #0 = { mustprogress nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { mustprogress nounwind willreturn allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc" }
attributes #2 = { mustprogress nounwind willreturn memory(readwrite, argmem: none, target_mem: none) }
