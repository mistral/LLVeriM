; control: the pun of pun_h_i64.ll, compared with ptrtoint @h (address-free result).
@h = global i32 5

define i32 @main() {
  %s = alloca ptr, align 8
  store ptr @h, ptr %s, align 8
  %v = load i64, ptr %s, align 8
  %a = ptrtoint ptr @h to i64
  %c = icmp eq i64 %v, %a
  %r = zext i1 %c to i32
  ret i32 %r
}
