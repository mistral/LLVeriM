; nonnull (LangRef "Parameter Attributes"): a null argument is poison, which noundef makes UB.
define i32 @f(ptr nonnull noundef %p) {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f(ptr null)
  ret i32 %r
}
