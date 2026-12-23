; noundef on a return value (LangRef "Parameter Attributes"): the callee returns poison.
define noundef i32 @f(i32 %x) {
  %y = add nsw i32 %x, 1
  ret i32 %y
}
define i32 @main() {
  %r = call i32 @f(i32 2147483647)
  ret i32 0
}
