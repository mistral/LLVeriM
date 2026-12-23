; Pointer bytes read through an integer leaf of an aggregate give the address, as a scalar load
; does (docs: readings of LangRef, "Pointer bytes read through an integer leaf"): the leaf equals
; `ptrtoint`, so the program returns 1 (it was poison here before the integer leaves were resolved,
; hence the file's name).
define i32 @main() {
  %a = alloca i32, align 4
  %slot = alloca ptr, align 8
  store ptr %a, ptr %slot, align 8
  %s = load { i64 }, ptr %slot, align 8
  %x = extractvalue { i64 } %s, 0
  %y = ptrtoint ptr %a to i64
  %c = icmp eq i64 %x, %y
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
