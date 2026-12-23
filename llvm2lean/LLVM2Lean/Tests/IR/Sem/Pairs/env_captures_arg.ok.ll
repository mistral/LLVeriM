; Control: `@f`'s parameter keeps its rights after the call.
@G = global ptr null
declare void @ext(ptr)
declare void @peek(ptr) memory(argmem: read)
define void @f(ptr %p) {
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
