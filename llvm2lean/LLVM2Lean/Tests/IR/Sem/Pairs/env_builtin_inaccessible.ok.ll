; Control: `@f` may access inaccessible memory too, as Clang infers for a caller of `malloc`.
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f() memory(argmem: readwrite, inaccessiblemem: readwrite) {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
