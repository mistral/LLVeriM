; UB: the empty range on a vector argument poisons every lane (Val.poisonIntsList).
define void @f(<2 x i32> noundef range(i32 0, 0) %x) {
  ret void
}
define i32 @main() {
  call void @f(<2 x i32> <i32 5, i32 6>)
  ret i32 0
}
