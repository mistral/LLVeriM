; dereferenceable(8) (LangRef "Parameter Attributes"): the argument points to a 4-byte object.
define i32 @f(ptr dereferenceable(8) %p) {
  ret i32 1
}
define i32 @main() {
  %a = alloca i32, align 8
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
