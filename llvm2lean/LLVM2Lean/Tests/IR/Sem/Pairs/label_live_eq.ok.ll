; Control: the same select on a comparison with null.
define i32 @main() {
entry:
  %c = icmp ne ptr blockaddress(@main, %d1), null
  %p = select i1 %c, ptr blockaddress(@main, %d1), ptr blockaddress(@main, %d2)
  indirectbr ptr %p, [label %d1, label %d2]
d1:
  ret i32 3
d2:
  ret i32 4
}
