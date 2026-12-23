; G8 probe: a defined function returns an inttoptr pointer; the caller only compares it through
; ptrtoint. Expected ret 7.
define ptr @g(i64 %x) {
entry:
  %p = inttoptr i64 %x to ptr
  ret ptr %p
}

define i32 @main() {
entry:
  %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64
  %p = call ptr @g(i64 %x)
  %y = ptrtoint ptr %p to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
