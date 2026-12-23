; G8 probe: the callee builds an inttoptr pointer and stores it into the caller's
; stack slot (passed as an argument), so a wildcard pointer cell is in the caller's memory when the
; callee's frame is popped. The caller reloads it and compares it through ptrtoint. Expected ret 7.
define void @put(ptr %s, i64 %x) {
entry:
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr %s, align 8
  ret void
}

define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = alloca ptr, align 8
  %x = ptrtoint ptr %a to i64
  call void @put(ptr %s, i64 %x)
  %q = load ptr, ptr %s, align 8
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
