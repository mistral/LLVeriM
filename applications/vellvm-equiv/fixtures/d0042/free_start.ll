declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %q = call ptr @malloc(i64 16)
  call void @free(ptr %q)
  call void @free(ptr %p)
  ret i32 0
}
