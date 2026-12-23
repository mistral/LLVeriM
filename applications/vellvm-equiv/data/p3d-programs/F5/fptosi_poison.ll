; P3d F5: fptosi out of range is poison on both sides
define i32 @main() {
entry:
  %r = fptosi double 1.0e10 to i32
  ret i32 %r
}
