; ModuleID = 'c67-realloc-addr0.ll'
source_filename = "c67-realloc-addr0.ll"

; Function Attrs: nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @malloc(i64 noundef) #0

; Function Attrs: allockind("realloc") allocsize(1)
declare ptr @realloc(ptr allocptr, i64) #1

declare void @free(ptr)

define i32 @main() {
  %m = call dereferenceable_or_null(4) ptr @malloc(i64 4)
  store i32 7, ptr %m, align 4
  %a = ptrtoint ptr %m to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %n
  %r = call dereferenceable_or_null(8) ptr @realloc(ptr %z, i64 8)
  %malloc = call dereferenceable_or_null(8) ptr @malloc(i64 8)
  %v = load i32, ptr %m, align 4
  call void @free(ptr %malloc)
  call void @free(ptr %r)
  call void @free(ptr nonnull %m)
  ret i32 %v
}

attributes #0 = { nofree nounwind willreturn allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
attributes #1 = { allockind("realloc") allocsize(1) "alloc-family"="malloc" }
