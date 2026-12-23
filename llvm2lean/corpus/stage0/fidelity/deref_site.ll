; dereferenceable(8) on the call site only: the argument points to a 4-byte object.
define i32 @f(ptr %p) {
  ret i32 1
}
define i32 @main() {
  %a = alloca i32, align 8
  %r = call i32 @f(ptr dereferenceable(8) %a)
  ret i32 %r
}
