; an alloca and a malloc after a wildcard pointer
; (%p = inttoptr (ptrtoint %a)) is stored to memory, so both steps run on a memory that holds
; wildcard pointer bytes (LockF6 at wild := true, not at false). g7_roundtrip.ll's prefix.
; Expected ret 7.
declare ptr @malloc(i64)
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = alloca ptr, align 8
  %x = ptrtoint ptr %a to i64
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr %s, align 8
  %t = alloca ptr, align 8
  %h = call ptr @malloc(i64 8)
  %q = load ptr, ptr %s, align 8
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
