; Two reachable label addresses compared (UB; opt -O2 gives `ret i32 3`). llubi: ret 4.
define i32 @main() {
entry:
  %c = icmp eq ptr blockaddress(@main, %d1), blockaddress(@main, %d2)
  %p = select i1 %c, ptr blockaddress(@main, %d1), ptr blockaddress(@main, %d2)
  indirectbr ptr %p, [label %d1, label %d2]
d1:
  ret i32 3
d2:
  ret i32 4
}
