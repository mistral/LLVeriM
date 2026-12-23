define i32 @main() {
entry:
  %f = freeze i32 poison
  %r = and i32 %f, 7
  ret i32 %r
}
