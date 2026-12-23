; Control: a label address compared with null, which it never equals (LangRef `blockaddress`).
define i32 @main() {
entry:
  %c = icmp eq ptr blockaddress(@main, %d1), null
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
d1:
  ret i32 3
d2:
  ret i32 4
}
