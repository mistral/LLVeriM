; noundef on the call site only: a poison argument.
define i32 @f(i32 %x) {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f(i32 noundef poison)
  ret i32 %r
}
