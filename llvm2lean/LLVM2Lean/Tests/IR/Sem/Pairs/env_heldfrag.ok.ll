; Control: `@ext` may capture `%p`, so the pointer it stores in `@G` stays usable after the call.
@G = global ptr null
declare void @ext(ptr)
define void @f(ptr %p) {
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
