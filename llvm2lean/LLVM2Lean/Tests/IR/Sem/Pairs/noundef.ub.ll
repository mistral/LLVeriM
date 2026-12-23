; noundef (LangRef "Parameter Attributes"): a poison argument.
define i32 @f(i32 noundef %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @f(i32 poison)
  ret i32 %r
}
