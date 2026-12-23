; Pointer bytes read at a scalar integer type give the address.
define i32 @main() {
  %a = alloca i32, align 4
  %slot = alloca ptr, align 8
  store ptr %a, ptr %slot, align 8
  %x = load i64, ptr %slot, align 8
  %y = ptrtoint ptr %a to i64
  %c = icmp eq i64 %x, %y
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
