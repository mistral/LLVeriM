; `@f`'s `captures(none)` parameter reaches `@ext`, which stores a pointer to `%a` in `@G`; after `@f`
; returned, `main` hands it to `@peek`, which may read through it.
@G = global ptr null
declare void @ext(ptr)
declare void @peek(ptr) memory(argmem: read)
define void @f(ptr captures(none) %p) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %q = load ptr, ptr @G
  call void @peek(ptr %q)
  %v = load i32, ptr %a
  ret i32 %v
}
