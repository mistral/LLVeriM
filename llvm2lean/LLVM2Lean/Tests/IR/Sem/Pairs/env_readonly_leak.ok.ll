; Control: the pointer stored in `@G` is `%q`, which aliases `%p` but is not based on it.
@G = global ptr null
declare void @ext()
define void @f(ptr readonly %p, ptr %q) {
  store ptr %q, ptr @G
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a, ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
