; nofree on a parameter: @f frees the same block through another parameter, not based on it.
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr nofree %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m, ptr %m)
  ret i32 0
}
