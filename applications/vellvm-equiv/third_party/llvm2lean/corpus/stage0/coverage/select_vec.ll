; ret 5: select with a vector condition, lane by lane (Val.select vector arm).
define i32 @main() {
  %s = select <2 x i1> <i1 true, i1 false>, <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>
  %a = extractelement <2 x i32> %s, i32 0
  %b = extractelement <2 x i32> %s, i32 1
  %r = add i32 %a, %b
  ret i32 %r
}
