; ptrmix-witness-fd07 probe 5 (arm 1, aggregate leaf): {ptr} over &x's fragments with bytes 4-7 overwritten by an i32 0 (D-0059.ll).
define i32 @main() {
  %x = alloca i32, align 4
  %d = alloca ptr, align 8
  store ptr %x, ptr %d, align 8
  %h = getelementptr i8, ptr %d, i64 4
  store i32 0, ptr %h, align 4
  %v = load {ptr}, ptr %d, align 8
  %q = extractvalue {ptr} %v, 0
  %c = icmp eq ptr %q, null
  %r = zext i1 %c to i32
  ret i32 %r
}
