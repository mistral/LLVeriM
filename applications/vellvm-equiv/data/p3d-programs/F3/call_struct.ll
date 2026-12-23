; P3d F3: tyOk 3: a ptr parameter; instrF3: struct load/store through it (aggregate memory round-trip)
define void @swap(ptr %p) {
  %s = load {i32, i32}, ptr %p, align 4
  %a = extractvalue {i32, i32} %s, 0
  %b = extractvalue {i32, i32} %s, 1
  %t0 = insertvalue {i32, i32} undef, i32 %b, 0
  %t1 = insertvalue {i32, i32} %t0, i32 %a, 1
  store {i32, i32} %t1, ptr %p, align 4
  ret void
}

define i32 @main() {
  %p = alloca {i32, i32}, align 4
  %s0 = insertvalue {i32, i32} undef, i32 3, 0
  %s1 = insertvalue {i32, i32} %s0, i32 9, 1
  store {i32, i32} %s1, ptr %p, align 4
  call void @swap(ptr %p)
  %q = load {i32, i32}, ptr %p, align 4
  %a = extractvalue {i32, i32} %q, 0
  %b = extractvalue {i32, i32} %q, 1
  %t = mul i32 %a, 10
  %r = add i32 %t, %b
  ret i32 %r
}
