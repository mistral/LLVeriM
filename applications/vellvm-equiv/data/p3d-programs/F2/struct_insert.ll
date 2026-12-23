; P3d F2: opF2: insertvalue/extractvalue on a struct with mixed widths (tyOk 2: struct)
define i32 @main() {
  %s0 = insertvalue {i32, i8} undef, i32 40, 0
  %s1 = insertvalue {i32, i8} %s0, i8 2, 1
  %a = extractvalue {i32, i8} %s1, 0
  %b = extractvalue {i32, i8} %s1, 1
  %bz = zext i8 %b to i32
  %r = add i32 %a, %bz
  ret i32 %r
}
