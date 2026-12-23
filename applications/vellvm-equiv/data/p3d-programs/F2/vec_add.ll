; P3d F2: opF2: vector add/mul and extractelement (tyOk 2: integer vector)
define i32 @main() {
  %a = add <4 x i32> <i32 1, i32 2, i32 3, i32 4>, <i32 10, i32 20, i32 30, i32 40>
  %b = mul <4 x i32> %a, <i32 2, i32 2, i32 2, i32 2>
  %x = extractelement <4 x i32> %b, i32 2
  ret i32 %x
}
