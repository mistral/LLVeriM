; G7 probe: an inttoptr pointer stored to a stack slot, copied by
; llvm.memcpy to a global and a heap slot, and read back. Expected ret 7.
@gd = global ptr null
declare ptr @malloc(i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = alloca ptr, align 8
  %x = ptrtoint ptr %a to i64
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr %s, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr @gd, ptr %s, i64 8, i1 false)
  %h = call ptr @malloc(i64 8)
  call void @llvm.memcpy.p0.p0.i64(ptr %h, ptr @gd, i64 8, i1 false)
  %q = load ptr, ptr %h, align 8
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
