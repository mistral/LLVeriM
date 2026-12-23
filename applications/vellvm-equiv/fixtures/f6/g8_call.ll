; G8 probe: an inttoptr pointer passed to a defined function, which only compares it through
; ptrtoint. Expected ret 7.
define i32 @f(ptr %p, i64 %x) {
entry:
  %y = ptrtoint ptr %p to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}

define i32 @main() {
entry:
  %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64
  %p = inttoptr i64 %x to ptr
  %r = call i32 @f(ptr %p, i64 %x)
  ret i32 %r
}
