define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %f = freeze i32 %a
  %r = and i32 %f, 7
  ret i32 %r
}
