define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = fadd double %n, 1.0
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}
