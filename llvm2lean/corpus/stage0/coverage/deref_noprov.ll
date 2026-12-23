; UB: a dereferenceable(4) argument without provenance at a call (Frame.lean checkDeref).
define i32 @f(ptr dereferenceable(4) %p) {
  ret i32 0
}
define i32 @main() {
  %p = inttoptr i64 4096 to ptr
  %r = call i32 @f(ptr dereferenceable(4) %p)
  ret i32 %r
}
