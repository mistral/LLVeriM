; `@f`'s `nofree` parameter reaches `@ext`, which frees the block while `@f` runs; the only
; pointer to it the environment holds is based on `%p`.
declare ptr @malloc(i64)
declare void @ext(ptr)
define void @f(ptr nofree %p, ptr %q) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m, ptr %m)
  ret i32 0
}
