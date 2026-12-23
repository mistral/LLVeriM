; UB: a dereferenceable(4) return value without provenance (Frame.lean checkAttrs).
define dereferenceable(4) ptr @f() {
  %p = inttoptr i64 4096 to ptr
  ret ptr %p
}
define i32 @main() {
  %r = call ptr @f()
  ret i32 0
}
