define i32 @main() {
  %d = fadd double 0x7FF0000000000001, 3.14
  %b = bitcast double %d to i64
  %c = icmp eq i64 %b, 9218868437227405313
  %r = zext i1 %c to i32
  ret i32 %r
}
