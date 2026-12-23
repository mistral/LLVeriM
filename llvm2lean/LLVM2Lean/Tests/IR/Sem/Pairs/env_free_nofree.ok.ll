; Control: `@ext` gets `%q`, an alias not based on the `nofree` parameter, and frees through it:
; "it is still possible to free the underlying object through a pointer that is not based on the
; argument" (LangRef c46feed:1589-1590).
declare ptr @malloc(i64)
declare void @ext(ptr)
define void @f(ptr nofree %p, ptr %q) {
  call void @ext(ptr %q)
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m, ptr %m)
  ret i32 0
}
