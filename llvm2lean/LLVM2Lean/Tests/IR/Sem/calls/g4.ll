@g = global <3 x i1> <i1 1, i1 0, i1 1>
define i32 @main() {
  %v = load <3 x i1>, ptr @g
  %e = extractelement <3 x i1> %v, i32 2
  %r = zext i1 %e to i32
  ret i32 %r
}
