define i32 @main() {
entry:
  %v = load {}, ptr null
  store [0 x i32] zeroinitializer, ptr null
  ret i32 0
}
