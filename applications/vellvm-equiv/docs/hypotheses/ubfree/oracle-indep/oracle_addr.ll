; mutation: the alloca's address is observed (ptrtoint, outside F4).
; At the zero oracle the block is placed at 80 and main returns 0; a placement answer that
; moves it (a LibOk oracle: chooseInt answers other than 1) reaches a null load, UB.
define i32 @main() {
  %p = alloca i32, align 4
  %a = ptrtoint ptr %p to i64
  %c = icmp eq i64 %a, 80
  br i1 %c, label %ok, label %bad
ok:
  ret i32 0
bad:
  %v = load i32, ptr null, align 4
  ret i32 %v
}
