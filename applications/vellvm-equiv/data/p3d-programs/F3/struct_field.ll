; P3d F3: instrF3: alloca without align, struct field getelementptr inbounds
define i32 @main() {
  %p = alloca {i32, i32, i32}
  %f1 = getelementptr inbounds {i32, i32, i32}, ptr %p, i32 0, i32 1
  store i32 9, ptr %f1, align 4
  %f2 = getelementptr inbounds {i32, i32, i32}, ptr %p, i32 0, i32 2
  store i32 4, ptr %f2, align 4
  %s = load {i32, i32, i32}, ptr %p, align 4
  %a = extractvalue {i32, i32, i32} %s, 1
  %b = extractvalue {i32, i32, i32} %s, 2
  %r = sub i32 %a, %b
  ret i32 %r
}
