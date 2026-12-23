; A stored pointer loaded through an integer leaf of an aggregate reads its address bytes, as a
; scalar integer load does (`bitcast`'s rule for a byte-type value, applied to loads): the leaf
; equals `ptrtoint`, so the program returns 1.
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
