; readonly (LangRef "Parameter Attributes"): a store through the parameter.
define i32 @f(ptr readonly %p) {
  store i32 1, ptr %p
  ret i32 0
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
