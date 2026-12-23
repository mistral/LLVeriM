; P3d F2: protoX 2: a defined function taking and returning a struct by value
define {i32, i32} @swap({i32, i32} %p) {
  %a = extractvalue {i32, i32} %p, 0
  %b = extractvalue {i32, i32} %p, 1
  %q0 = insertvalue {i32, i32} undef, i32 %b, 0
  %q1 = insertvalue {i32, i32} %q0, i32 %a, 1
  ret {i32, i32} %q1
}

define i32 @main() {
  %p0 = insertvalue {i32, i32} undef, i32 3, 0
  %p1 = insertvalue {i32, i32} %p0, i32 9, 1
  %q = call {i32, i32} @swap({i32, i32} %p1)
  %a = extractvalue {i32, i32} %q, 0
  %b = extractvalue {i32, i32} %q, 1
  %t = mul i32 %a, 10
  %r = add i32 %t, %b
  ret i32 %r
}
