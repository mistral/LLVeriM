define i32 @main() {
entry:
  %x = fadd double 0x10000000000000001, 0.0
  %b = bitcast double %x to i64
  %t = trunc i64 %b to i32
  ret i32 %t
}
