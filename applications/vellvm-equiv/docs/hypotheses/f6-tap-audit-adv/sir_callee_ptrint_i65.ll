define i65 @f(ptr %p) {
  %v = ptrtoint ptr %p to i65
  ret i65 %v
}
define i32 @main() {
  %a = alloca i8, align 1
  %q = getelementptr i8, ptr %a, i64 -9223372036854775807
  %q2 = getelementptr i8, ptr %q, i64 -9223372036854775807
  %v = call i65 @f(ptr %q2)
  %h = lshr i65 %v, 64
  %r = trunc i65 %h to i32
  ret i32 %r
}
