declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i64 8)
  call void @free(ptr %p)
  %v = load {}, ptr %p
  ret i32 0
}
