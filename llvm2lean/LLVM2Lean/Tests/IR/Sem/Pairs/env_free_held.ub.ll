; `@f`'s `nofree` parameter is kept by `@keep`; `@rel` then frees the block while `@f` runs, through
; the only pointer to it the environment holds, which is based on `%p`.
declare ptr @malloc(i64)
declare void @keep(ptr)
declare void @rel()
define void @f(ptr nofree %p) {
  call void @keep(ptr %p)
  call void @rel()
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m)
  ret i32 0
}
