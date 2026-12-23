; P3d F3: instrF3: aggregate memory round-trip of a struct (store then load)
define i32 @main() {
  %p = alloca {i32, i32}
  %s0 = insertvalue {i32, i32} undef, i32 6, 0
  %s1 = insertvalue {i32, i32} %s0, i32 7, 1
  store {i32, i32} %s1, ptr %p, align 4
  %s = load {i32, i32}, ptr %p, align 4
  %a = extractvalue {i32, i32} %s, 0
  %b = extractvalue {i32, i32} %s, 1
  %r = mul i32 %a, %b
  ret i32 %r
}
