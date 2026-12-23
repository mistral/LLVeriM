; nofree: @f frees only a block it allocated itself; main frees its own block afterwards.
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr %p) nofree {
  %q = call ptr @malloc(i64 4)
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  call void @free(ptr %m)
  ret i32 0
}
