; `@f`'s `readonly` parameter reaches `@ext`, which stores a pointer to the same block in `@G`;
; `@f` loads it and writes through it. The environment could derive that pointer only from `%p`,
; so it is based on `%p`: UB.
@G = global ptr null
declare void @ext(ptr)
define void @f(ptr readonly %p) {
  call void @ext(ptr %p)
  %q = load ptr, ptr @G
  store i32 7, ptr %q
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
