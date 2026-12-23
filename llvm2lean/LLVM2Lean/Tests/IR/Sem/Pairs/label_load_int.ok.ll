; Control: the same bytes read back as a pointer and compared with null.
@tbl = global ptr blockaddress(@main, %d)
define i32 @main() {
entry:
  %p = load ptr, ptr @tbl
  %c = icmp eq ptr %p, null
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
d:
  ret i32 3
}
