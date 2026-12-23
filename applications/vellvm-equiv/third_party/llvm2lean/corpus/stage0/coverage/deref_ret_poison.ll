; UB: a poison dereferenceable(4) return value, no noundef (Frame.lean checkAttrs).
define dereferenceable(4) ptr @f() {
  ret ptr poison
}
define i32 @main() {
  %r = call ptr @f()
  ret i32 0
}
