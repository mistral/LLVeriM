; An inttoptr pointer stored to memory and read back
; as a pointer (byte-level copy of a wild pointer); it is only compared through ptrtoint. Expected ret 7.
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = alloca ptr, align 8
  %x = ptrtoint ptr %a to i64
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr %s, align 8
  %q = load ptr, ptr %s, align 8
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
