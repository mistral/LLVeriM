; G8 probe: an inttoptr pointer passed through a phi; it is only compared through ptrtoint.
; Expected ret 7.
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64
  %p = inttoptr i64 %x to ptr
  br label %next
next:
  %q = phi ptr [ %p, %entry ]
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
