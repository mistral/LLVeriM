; D-0059 control: the same {ptr} load over one pointer's 8 bytes in order (no integer store over them).
; Both sides: i32 0.
define i32 @main() {
  %x = alloca i32, align 4
  %d = alloca ptr, align 8
  store ptr %x, ptr %d, align 8
  %v = load {ptr}, ptr %d, align 8
  %q = extractvalue {ptr} %v, 0
  %c = icmp eq ptr %q, null
  %r = zext i1 %c to i32
  ret i32 %r
}
