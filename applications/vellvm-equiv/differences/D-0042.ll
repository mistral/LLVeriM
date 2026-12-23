declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %q = call ptr @malloc(i64 16)
  %r = getelementptr i8, ptr %p, i64 16
  call void @free(ptr %r)
  ret i32 1
}
