; writeonly (understood as memory(write), LangRef "Parameter Attributes"): a load through the
; parameter after the function's own store reads what it stored: 3.
define i32 @f(ptr writeonly %p) {
  store i32 3, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
