; Mutation of E2: store the address of @h to a ptr slot, load it back as i64
; (a pointer pun), and return its low bits. The value is the address of @h, so it depends
; on the oracle.
@h = global i32 5

define i32 @main() {
  %s = alloca ptr, align 8
  store ptr @h, ptr %s, align 8
  %v = load i64, ptr %s, align 8
  %t = trunc i64 %v to i32
  ret i32 %t
}
