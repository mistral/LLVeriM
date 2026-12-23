; Control for D-0054: the same zero-byte load and store without memory(...): ret 3 on both sides.
@g = global i32 0
define void @nm() noinline {
  %v = load {}, ptr @g
  store {} zeroinitializer, ptr @g
  ret void
}
define i32 @main() {
  call void @nm()
  ret i32 3
}
