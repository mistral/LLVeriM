; P3d F5: scalar bitcasts float -> i32 (1.0f is 0x3F800000) and i64 -> double, then fptosi to i32
define i32 @main() {
entry:
  %a = bitcast float 1.0 to i32
  %b = lshr i32 %a, 23
  %c = bitcast i64 4611686018427387904 to double
  %d = fptosi double %c to i32
  %r = add i32 %b, %d
  ret i32 %r
}
