; free declared with a nofree parameter: the built-in frees it (Libc.freeGuard).
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  ret i32 0
}
declare ptr @malloc(i64)
declare void @free(ptr nofree)
