define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  ret i32 %a
}
