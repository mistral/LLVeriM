define i32 @main() {
entry:
  %a = add i32 undef, 0
  %r = and i32 %a, 7
  ret i32 %r
}
