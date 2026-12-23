; P3d F2: protoX 2: a defined function taking and returning an integer vector by value
define <2 x i32> @dbl(<2 x i32> %v) {
  %r = add <2 x i32> %v, %v
  ret <2 x i32> %r
}

define i32 @main() {
  %v = call <2 x i32> @dbl(<2 x i32> <i32 4, i32 17>)
  %a = extractelement <2 x i32> %v, i32 0
  %b = extractelement <2 x i32> %v, i32 1
  %r = sub i32 %b, %a
  ret i32 %r
}
