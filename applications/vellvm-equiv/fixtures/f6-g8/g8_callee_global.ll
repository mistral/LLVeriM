; the callee stores an inttoptr pointer into a global, so a wildcard pointer
; cell is in global memory at the callee's return; main reloads it. Expected ret 7.
; (no `align` on @gp: an aligned global is outside InF6, as in fixtures/f6-g7/g7w_global.ll.)
@gp = global ptr null

define void @put(i64 %x) {
entry:
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr @gp, align 8
  ret void
}

define i32 @main() {
entry:
  %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64
  call void @put(i64 %x)
  %q = load ptr, ptr @gp, align 8
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
