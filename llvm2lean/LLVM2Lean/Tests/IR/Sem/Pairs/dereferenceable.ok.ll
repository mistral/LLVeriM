; dereferenceable(8): the argument points to an 8-byte object.
define i32 @f(ptr dereferenceable(8) %p) {
  ret i32 1
}
define i32 @main() {
  %a = alloca i64, align 8
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
