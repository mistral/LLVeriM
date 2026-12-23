; P3d F2: opF2: vector icmp, zext of <4 x i1>, vector select
define i32 @main() {
  %c = icmp slt <4 x i8> <i8 1, i8 -2, i8 3, i8 -4>, zeroinitializer
  %z = zext <4 x i1> %c to <4 x i32>
  %s = select <4 x i1> %c, <4 x i32> <i32 10, i32 20, i32 30, i32 40>, <4 x i32> %z
  %a = extractelement <4 x i32> %s, i32 1
  %b = extractelement <4 x i32> %s, i32 2
  %r = add i32 %a, %b
  ret i32 %r
}
