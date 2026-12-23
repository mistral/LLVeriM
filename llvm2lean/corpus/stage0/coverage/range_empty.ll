; UB: noundef with the empty range(i32 0, 0) makes the argument poison (Val.poisonInts).
define void @f(i32 noundef range(i32 0, 0) %x) {
  ret void
}
define i32 @main() {
  call void @f(i32 5)
  ret i32 0
}
