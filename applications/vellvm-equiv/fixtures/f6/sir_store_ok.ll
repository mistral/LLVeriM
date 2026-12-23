; rule 6, StoreInRange instance (store only, no memcpy): an in-range pointer is stored to a
; ptr slot, read back, and loaded through.
define i32 @main() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  %s = alloca ptr, align 8
  store ptr %x, ptr %s, align 8
  %q = load ptr, ptr %s, align 8
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
