; ret 3: getelementptr indexing into a vector type, stride = element store size (gepWalk).
define i32 @main() {
  %v = alloca <4 x i32>, align 16
  store <4 x i32> <i32 1, i32 2, i32 3, i32 4>, ptr %v
  %p = getelementptr <4 x i32>, ptr %v, i64 0, i64 2
  %x = load i32, ptr %p
  ret i32 %x
}
