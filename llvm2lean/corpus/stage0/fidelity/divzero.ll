define i32 @main() {
entry:
  %z = sub i32 1, 1
  %d = sdiv i32 10, %z
  ret i32 %d
}
