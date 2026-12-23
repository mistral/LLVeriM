; P3d F2: opF2: vector udiv with a zero lane (UB on both sides)
define i32 @main() {
  %d = udiv <2 x i32> <i32 8, i32 9>, <i32 2, i32 0>
  %a = extractelement <2 x i32> %d, i32 0
  ret i32 %a
}
