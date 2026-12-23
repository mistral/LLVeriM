; `@f` may access argument memory only; the built-in `malloc` it calls writes allocation state,
; which is inaccessible memory.
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f() memory(argmem: readwrite) {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
