define i32 @main() {
  %v = freeze <2 x i32> <i32 3, i32 poison>
  %a = extractelement <2 x i32> %v, i32 0
  %b = extractelement <2 x i32> %v, i32 1
  %c = and i32 %b, 7
  %r = add i32 %a, %c
  ret i32 %r
}
