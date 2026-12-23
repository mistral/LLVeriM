define i32 @main() {
  %p = add nsw i32 2147483647, 1
  %d = udiv i32 7, %p
  ret i32 %d
}
