; P3d F2: opF2: vector trunc/sext
define i32 @main() {
  %t = trunc <2 x i32> <i32 258, i32 -1> to <2 x i8>
  %s = sext <2 x i8> %t to <2 x i32>
  %a = extractelement <2 x i32> %s, i32 0
  %b = extractelement <2 x i32> %s, i32 1
  %r = add i32 %a, %b
  ret i32 %r
}
