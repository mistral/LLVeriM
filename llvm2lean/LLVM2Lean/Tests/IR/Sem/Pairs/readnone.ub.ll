; readnone (LangRef "Parameter Attributes"): a load through the parameter.
define i32 @f(ptr readnone %p) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
