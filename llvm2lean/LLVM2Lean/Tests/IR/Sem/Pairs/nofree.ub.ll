; nofree (LangRef "Function Attributes"): @f frees a block that existed when it was called.
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr %p) nofree {
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}
