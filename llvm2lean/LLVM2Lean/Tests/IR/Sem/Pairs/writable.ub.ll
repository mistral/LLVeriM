; writable (LangRef "Parameter Attributes"): the dereferenceable bytes are stored back on entry,
; but the argument points to a constant.
@c = constant i32 7
define i32 @g(ptr writable dereferenceable(4) %q) {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @g(ptr @c)
  ret i32 %r
}
