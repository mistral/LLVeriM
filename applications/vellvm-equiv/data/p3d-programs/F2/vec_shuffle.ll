; P3d F2: opF2: shufflevector and insertelement
define i32 @main() {
  %s = shufflevector <4 x i32> <i32 1, i32 2, i32 3, i32 4>, <4 x i32> <i32 5, i32 6, i32 7, i32 8>, <4 x i32> <i32 7, i32 0, i32 5, i32 2>
  %i = insertelement <4 x i32> %s, i32 100, i32 1
  %a = extractelement <4 x i32> %i, i32 0
  %b = extractelement <4 x i32> %i, i32 1
  %r = add i32 %a, %b
  ret i32 %r
}
