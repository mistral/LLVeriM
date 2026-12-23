declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  store i32 7, ptr %q, align 4
  %v = load i32, ptr %q, align 4
  call void @free(ptr %q)
  ret i32 %v
}
