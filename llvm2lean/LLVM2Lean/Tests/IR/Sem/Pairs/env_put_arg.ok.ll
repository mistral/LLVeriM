; Control: `@f`'s parameter is not `readonly`.
@G = global ptr null
declare void @ext(ptr)
declare void @put(ptr) memory(argmem: readwrite)
define void @f(ptr %p) {
  call void @ext(ptr %p)
  %q = load ptr, ptr @G
  call void @put(ptr %q)
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
